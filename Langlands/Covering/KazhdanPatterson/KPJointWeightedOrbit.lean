import Langlands.Covering.KazhdanPatterson.KPJointAdelicOrbit
import Langlands.Covering.KazhdanPatterson.KPTraceWeightedOrbit

/-! # Weyl matching for a joint infinite block and finite factors -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory _root_.MeasureTheory.Measure QuotientIntegration BaseChange JacquetLanglands
open TraceFormula Global
open scoped Classical
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

private theorem integral_joint_prod {ι κ : Type} [Fintype ι] [Fintype κ]
    {X : ι ⊕ κ → Type} [∀ i, MeasurableSpace (X i)]
    (ν : ∀ i, Measure (X i)) [∀ i, SigmaFinite (ν i)]
    (a : (∀ i, X (.inl i)) → ℂ) (f : ∀ j, X (.inr j) → ℂ) :
    (∫ q, a (fun i => q (.inl i)) * ∏ j, f j (q (.inr j)) ∂Measure.pi ν) =
      (∫ p, a p ∂Measure.pi (fun i => ν (.inl i))) * ∏ j, ∫ t, f j t ∂ν (.inr j) := by
  have : ∀ i, SigmaFinite (ν (.inl i)) := fun i => inferInstance
  have : ∀ j, SigmaFinite (ν (.inr j)) := fun j => inferInstance
  refine ((measurePreserving_sumPiEquivProdPi ν).integral_comp'
    (fun p => a p.1 * ∏ j, f j (p.2 j))).trans ?_
  rw [integral_prod_mul a (fun p : ∀ j, X (.inr j) => ∏ j, f j (p j)), integral_fintype_prod_eq_prod f]

variable {K : Type} [Field K] [NumberField K] {r : ℕ} (S : Finset (FinitePlace K))
local notation "V" => KTheory.NumberFieldPlace K
local notation "I" => NumberField.InfinitePlace K
local notation "G" => AdelicGL K r
local notation "R" => kpTraceNormOneEmbedding K r
local notation "C" => twistedCentralizer (MonoidHom.id _)
local notation "T" => kpSelectedCoverPlaces S
local notation "L" => fun w => GeneralLinear r (KTheory.placeCompletion K w)
local notation "B" => fun w => baseChange K (KTheory.placeCompletion K w) r
local notation "E" => kpAdelicGLEval r

/-- All infinite places followed by the selected finite places, grouped by type. -/
def kpJointPlaces : I ⊕ S ↪ V where
  toFun := Sum.elim Sum.inr (fun v => .inl v.val)
  inj' := by
    rintro (v | v) (w | w) <;> simp

local notation "e" => kpJointPlaces S

theorem kpJointPlaces_mem (i : I ⊕ S) : e i ∈ T := by
  cases i with
  | inl v => exact Finset.inr_mem_disjSum.mpr (Finset.mem_univ v)
  | inr v => exact Finset.inl_mem_disjSum.mpr v.property

private theorem weyl_prod {x : RationalGL K r} (hx : IsRegularSemisimple x)
    (hs : kpTraceWeylSupport x hx ⊆ S) :
    (∏ v : I, (kpTracePlaceWeyl x (.inr v) : ℂ)) *
      (∏ v : S, (kpTracePlaceWeyl x (.inl v.val) : ℂ)) = 1 := by
  rw [← Complex.ofReal_prod, ← Complex.ofReal_prod, ← Complex.ofReal_mul,
    Finset.univ_eq_attach, Finset.prod_attach S (fun v => kpTracePlaceWeyl x (.inl v))]
  exact (congrArg Complex.ofReal (kpTrace_weyl_product hx S hs)).trans Complex.ofReal_one

/-- A joint comparison at infinity suffices together with the separate finite comparisons.
The same unselected factor occurs on the two orbits. -/
theorem kpJointOrbitProducts.of_weyl {hr : r ≠ 0} {x y : RationalGL K r}
    (hx : IsRegularSemisimple x) (hy : IsRegularSemisimple y)
    (hs : kpTraceWeylSupport x hx ∪ kpTraceWeylSupport y hy ⊆ S)
    (a d : (∀ v : I, LeftQuotient (C ((B) (.inr v) x))) → ℂ)
    (f u : ∀ v : FinitePlace K, LeftQuotient (C ((B) (.inl v) x)) → ℂ) (ψ : G → ℂ)
    (hψ : ∀ g h : G, (∀ w ∉ T, E w g = E w h) → ψ g = ψ h)
    {F U : LeftQuotient (C (R x)) → ℂ}
    (hF : ∀ g : G, F (Quotient.mk _ ((kpTraceNormSplit hr).symm g).2) =
      a (fun v => Quotient.mk _ (E (.inr v) g)) * (∏ v ∈ S, f v (Quotient.mk _ (E (.inl v) g))) *
        ψ (g⁻¹ * (R x).val * g))
    (hU : ∀ g : G, U (Quotient.mk _ ((kpTraceNormSplit hr).symm g).2) =
      d (fun v => Quotient.mk _ (E (.inr v) g)) * (∏ v ∈ S, u v (Quotient.mk _ (E (.inl v) g))) *
        ψ (g⁻¹ * (R x).val * g))
    (ha : ∀ ν : ∀ v : I, Measure (LeftQuotient (C ((B) (.inr v) x))), (∀ v, (ν v).Regular) →
      (∀ v, ∀ g : (L) (.inr v), MeasurePreserving (rightTranslate _ g) (ν v) (ν v)) →
      (∏ v : I, (kpTracePlaceWeyl x (.inr v) : ℂ)) * (∫ q, a q ∂Measure.pi ν) =
        (∏ v : I, (kpTracePlaceWeyl y (.inr v) : ℂ)) * ∫ q, d q ∂Measure.pi ν)
    (hm : ∀ v ∈ S, ∀ ν : Measure (LeftQuotient (C ((B) (.inl v) x))), ν.Regular →
      (∀ g : (L) (.inl v), MeasurePreserving (rightTranslate _ g) ν ν) →
      (kpTracePlaceWeyl x (.inl v) : ℂ) * (∫ q, f v q ∂ν) =
        (kpTracePlaceWeyl y (.inl v) : ℂ) * ∫ q, u v q ∂ν) :
    kpJointOrbitProducts e hr x F U := by
  have ht (g : G) : ψ (((kpJointAdelicSplit e).symm g).2.val) = ψ g := by
    apply hψ
    intro w hw
    apply kpJointAdelicSplit_snd
    rintro ⟨i,rfl⟩
    exact hw (kpJointPlaces_mem S i)
  refine ⟨fun q => a (fun v => q (.inl v)) * ∏ v : S, f v.val (q (.inr v)),
    fun q => d (fun v => q (.inl v)) * ∏ v : S, u v.val (q (.inr v)), fun g => ψ g.val, ?_, ?_, ?_⟩
  · intro g
    dsimp only
    rw [ht, hF, ← Finset.prod_attach S (fun v => f v (Quotient.mk _ (E (.inl v) g))),
      Finset.univ_eq_attach]
    rfl
  · intro g
    dsimp only
    rw [ht, hU, ← Finset.prod_attach S (fun v => u v (Quotient.mk _ (E (.inl v) g))),
      Finset.univ_eq_attach]
    rfl
  · intro ν hreg hright hσ
    have hp := Finset.prod_congr (s₁ := Finset.univ) rfl fun v : S => fun _ =>
      hm v.val v.property (ν (.inr v)) (hreg (.inr v)) (hright (.inr v))
    rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at hp
    have hi := ha (fun v => ν (.inl v)) (fun v => hreg (.inl v)) (fun v => hright (.inl v))
    have h := congrArg₂ (· * ·) hi hp
    rw [mul_mul_mul_comm, mul_mul_mul_comm (∏ v : I, (kpTracePlaceWeyl y (.inr v) : ℂ)),
      weyl_prod S hx (Finset.union_subset_iff.mp hs).1,
      weyl_prod S hy (Finset.union_subset_iff.mp hs).2, one_mul, one_mul] at h
    rw [integral_joint_prod ν a (fun v => f v.val), integral_joint_prod ν d (fun v => u v.val)]
    exact h

end Langlands.KazhdanPatterson
