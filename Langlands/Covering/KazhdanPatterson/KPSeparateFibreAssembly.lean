import Langlands.Covering.KazhdanPatterson.KPSatakeFibreSum

/-! # Simultaneous expansion from separate fibre sums -/
noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open MeasureTheory MeasureTheory.Measure Langlands.Global Langlands.Automorphic
open Langlands.BaseChange Langlands.Correspondence Langlands.Unramified Langlands.TraceFormula
open IsDedekindDomain Filter NumberField KTheory GlobalClassFieldTheory.Reciprocity

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel

variable {K : Type} [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)]
  {n r : ℕ} {e : ∀ v : HeightOneSpectrum (𝓞 K),
    FiniteCompletion K v ≃+* (HeightOneSpectrum.adicAbv K v).Completion}
  {V : Finset (Global.FinitePlace K)}

namespace KPSphericalCuspidalFamily

local notation "I" => KPSphericalCuspidalFamily n r e V
variable {X : Type} {L : KPSphericalCuspidalFamily n r e V → X → Prop}

/-- A common real label on each distinct lift fibre. All empty fibres share a label. -/
def FibreLabels (L : I → X → Prop) (d : I ⊕ X → ℝ) : Prop :=
  (∀ i j, d (.inl i) = d (.inl j) ↔ L i = L j) ∧
  (∀ i x, L i x → d (.inr x) = d (.inl i))

theorem CompatibleFibres.exists_labels (hL : CompatibleFibres L) (B : Set X)
    (hB : B.Countable) (hm : ∀ i x, L i x → x ∈ B) : ∃ d, FibreLabels L d := by
  classical
  let : Countable B := hB.to_subtype
  let F := Set.range L
  let pick (p : F) : Option B :=
    if h : ∃ x : B, p.val x.val then some h.choose else none
  have hi : Function.Injective pick := by
    rintro ⟨_,i,rfl⟩ ⟨_,j,rfl⟩ he
    change (if h : ∃ x : B, L i x.val then some h.choose else none) =
      (if h : ∃ x : B, L j x.val then some h.choose else none) at he
    apply Subtype.ext
    split at he <;> split at he
    · rename_i hx hy
      have eq : hx.choose = hy.choose := Option.some.inj he
      exact hL.2 i j (hL.1 i j _ hx.choose_spec (eq.symm ▸ hy.choose_spec))
    · contradiction
    · contradiction
    · rename_i hx hy
      funext x
      exact propext ⟨fun h => (hx ⟨⟨x,hm i x h⟩,h⟩).elim,
        fun h => (hy ⟨⟨x,hm j x h⟩,h⟩).elim⟩
  obtain ⟨u,hu⟩ := exists_injective_nat (Option B)
  let a (i : I) : ℝ := u (pick ⟨L i,i,rfl⟩)
  have ha (i j : I) : a i = a j ↔ L i = L j := by
    constructor
    · exact fun h => congrArg Subtype.val (hi (hu (Nat.cast_injective (R := ℝ) h)))
    · exact fun h => congrArg (fun z : F => (u (pick z) : ℝ)) (Subtype.ext h)
  let b (x : X) := if h : ∃ i, L i x then a h.choose else 0
  refine ⟨Sum.elim a b, ha, fun i x hx => ?_⟩
  have h : ∃ j, L j x := ⟨i,hx⟩
  change b x = a i
  rw [show b x = a h.choose from dite_eq_left h]
  exact (ha _ _).mpr (hL.2 _ _ (hL.1 _ _ _ h.choose_spec hx))

/-- For each real label, use a single representative of the fibre bearing that label.
The input weights need only be summable separately on their respective fibres. -/
theorem FibreLabels.assemble {d : I ⊕ X → ℝ} (hd : FibreLabels L d) (hL : CompatibleFibres L)
    (w : I → X → ℂ) (hw : ∀ i, Summable (fun x : {x // L i x} => w i x.val))
    (t : ℝ) (z : ℂ) :
    ∃ (b : X → ℂ) (l : IsobaricData K → ℂ),
      KPFiniteSatakeExpansion V r b l
        (fun i : I => PositiveRankCuspidalClass.ofFixedRank i.val.1.isoClass) parameters L ∧
      (∀ x, b x ≠ 0 → ∃ i, L i x) ∧
      ∀ i, ∃ j, i.parameters = j.parameters ∧
        (∀ x, L i x → b x = (if d (.inr x) = t then w j x else 0) * z) ∧
        l i.datum = (if d (.inl i) = t then ∑' x : {x // L j x}, w j x.val else 0) * z := by
  classical
  suffices ∃ b : X → ℂ, Summable b ∧ (∀ x, b x ≠ 0 → ∃ i, L i x) ∧
      ∀ i, ∃ j, i.parameters = j.parameters ∧
        ∀ x, L i x → b x = (if d (.inr x) = t then w j x else 0) * z by
    obtain ⟨b,hb,hs,h⟩ := this
    obtain ⟨l,hexp,hl,-⟩ := exists_satakeExpansion hL hb hs
    refine ⟨b,l,hexp,hs,fun i => ?_⟩
    obtain ⟨j,hij,he⟩ := h i
    refine ⟨j,hij,he,?_⟩
    rw [← (hl i).tsum_eq, ← hL.2 i j hij]
    split_ifs with ht
    · rw [← tsum_mul_right]
      exact tsum_congr fun x => (he _ x.property).trans (by rw [hd.2 _ _ x.property, ite_eq_left ht])
    · rw [zero_mul]
      have hz : ∀ x : {x // L i x}, b x.val = 0 := fun x => (he _ x.property).trans (by
        rw [hd.2 _ _ x.property, ite_eq_right ht, zero_mul])
      simp only [hz, tsum_zero]
  by_cases h : ∃ k, d (.inl k) = t ∧ ∃ x, L k x
  · obtain ⟨k,hk,y,hy⟩ := h
    let S := {x | L k x}
    have hsum : Summable (S.indicator (w k)) := summable_subtype_iff_indicator.mp (hw k)
    refine ⟨fun x => S.indicator (w k) x * z, hsum.mul_right z, fun x hx => ⟨k,?_⟩, fun i => ?_⟩
    · by_contra hn
      exact hx (by simp only [Set.indicator_of_notMem (show x ∉ S from hn), zero_mul])
    by_cases ht : d (.inl i) = t
    · have he := (hd.1 i k).mp (ht.trans hk.symm)
      refine ⟨k,hL.1 i k y (he.symm ▸ hy) hy,fun x hx => ?_⟩
      simp only [Set.indicator_of_mem (show x ∈ S from (show L k x from he ▸ hx)), hd.2 i x hx, ite_eq_left ht]
    · refine ⟨i,rfl,fun x hx => ?_⟩
      have hn : x ∉ S := fun h' => ht ((hd.2 i x hx).symm.trans ((hd.2 k x h').trans hk))
      simp only [Set.indicator_of_notMem hn, hd.2 i x hx, ite_eq_right ht]
  · refine ⟨fun _ => 0, summable_zero, fun _ hx => (hx rfl).elim, fun i => ⟨i,rfl,fun x hx => ?_⟩⟩
    rw [hd.2 i x hx, ite_eq_right (fun ht => h ⟨i,ht,x,hx⟩), zero_mul]

end KPSphericalCuspidalFamily
end Langlands.KazhdanPatterson
