import Langlands.BaseChange.Unitary.SimilitudeCentralizerBoxNormalization

/-! # A choice of real Haar normalization for the ordinary centralizer -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 2200
set_option maxHeartbeats 1000000

open AlgebraicGeometry CategoryTheory MeasureTheory
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.QuotientIntegration
open Langlands.GroupScheme Langlands.TraceFormula
open scoped CategoryTheory.MonObj

namespace Langlands.BaseChange.Unitary
variable (k : Type) [Field k] [NumberField k]
  (G : GroupScheme (Spec (CommRingCat.of k))) [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

set_option hygiene false in local notation "X" => AdelicGroupPoints k G
set_option hygiene false in local notation "Y" => InfiniteAdelicGroupPoints k G
set_option hygiene false in local notation "V" => Langlands.Global.FinitePlace k
set_option hygiene false in local notation "Xv" => fun v : V => PlaceGroupPoints k G (Sum.inr v)
set_option hygiene false in local notation "π" => fun v : V => atPlace k G (Sum.inr v)

private local instance : MeasurableSpace Y := borel _
private local instance : BorelSpace Y := ⟨rfl⟩

open scoped _root_.Topology

private theorem positive_mass {P : Type} [Group P] [TopologicalSpace P] [T2Space P]
    [IsTopologicalGroup P] [MeasurableSpace P] [BorelSpace P] (x : P)
    (m : Measure (twistedCentralizer (MonoidHom.id P) x)) [m.IsHaarMeasure]
    (B : Set P) (hB : IsCompact B) (hB' : B ∈ 𝓝 (1 : P)) :
    0 < (m (Subtype.val ⁻¹' B)).toReal := by
  have h := isClosed_twistedCentralizer (MonoidHom.id P) continuous_id x
  have hc := h.isClosedEmbedding_subtypeVal.isCompact_preimage hB
  have hn : Subtype.val ⁻¹' B ∈ 𝓝 (1 : twistedCentralizer (MonoidHom.id P) x) :=
    continuous_subtype_val.continuousAt.preimage_mem_nhds hB'
  exact ENNReal.toReal_pos (Measure.measure_pos_of_mem_nhds m hn).ne' hc.measure_lt_top.ne

private theorem rescale {P : Type} [Group P] [TopologicalSpace P] [T2Space P]
    [IsTopologicalGroup P] [MeasurableSpace P] [BorelSpace P] [LocallyCompactSpace P]
    (x : P) (A : Set P) (hA : IsCompact A) (ha : A ∈ 𝓝 (1 : P))
    (a b : ℝ) (ha' : 0 < a) (hb : 0 < b) :
    ∃ ν : Measure (twistedCentralizer (MonoidHom.id P) x), ν.IsHaarMeasure ∧
      a = (ν (Subtype.val ⁻¹' A)).toReal * b := by
  let : LocallyCompactSpace (twistedCentralizer (MonoidHom.id P) x) :=
    (isClosed_twistedCentralizer (MonoidHom.id P) continuous_id x).locallyCompactSpace
  let m : Measure (twistedCentralizer (MonoidHom.id P) x) := Measure.haar
  have hm := positive_mass x Measure.haar A hA ha
  let r := a / ((m (Subtype.val ⁻¹' A)).toReal * b)
  have hr : 0 < r := div_pos ha' (mul_pos hm hb)
  refine ⟨ENNReal.ofReal r • m, Measure.IsHaarMeasure.smul Measure.haar
    (ENNReal.ofReal_pos.mpr hr).ne' ENNReal.ofReal_ne_top, ?_⟩
  dsimp only [r, m]
  rw [Measure.smul_apply, smul_eq_mul, ENNReal.toReal_mul, ENNReal.toReal_ofReal hr.le,
    mul_assoc, div_mul_cancel₀ _ (mul_pos hm hb).ne']

/-- Choose the archimedean normalization by the ratio of the adelic mass to
the positive product of local masses. -/
theorem similitudeCentralizerBoxNormalization : SimilitudeCentralizerBoxNormalization k G := by
  intro S U R x M hM n
  obtain ⟨A, hA, ha⟩ := exists_compact_mem_nhds (1 : Y)
  let K : Set (FiniteAdelicGroupPoints k G) := {z | ∀ v, finiteTensorProjection k G v z ∈ U.level v}
  let B := (split k G) ⁻¹' (A ×ˢ K)
  have hc : IsCompact B := (split k G).toHomeomorph.isCompact_preimage.mpr
    (hA.prod U.compactProduct)
  have hn : B ∈ 𝓝 (1 : X) := by
    apply (split k G).continuous.continuousAt.preimage_mem_nhds
    change A ×ˢ K ∈ 𝓝 (split k G 1)
    rw [map_one]
    have hK : (1 : FiniteAdelicGroupPoints k G) ∈ K := fun v => by
      rw [map_one]
      exact (U.level v).one_mem
    exact prod_mem_nhds ha (U.openProduct.mem_nhds hK)
  have he : similitudeCentralizerBox k G U (MonoidHom.id X) x R A (fun v => U.level v) =
      Subtype.val ⁻¹' B := by
    ext c
    change _ ∧ _ ∧ _ ↔ infinite k G c.val ∈ A ∧ finite k G c.val ∈ K
    simp only [K, Set.mem_ofPred_eq, finiteTensorProjection_finite]
    exact and_congr_right fun _ => ⟨fun ⟨h, h'⟩ v => by
      by_cases hv : v ∈ R
      · exact h v hv
      · exact h' v hv, fun h => ⟨fun v _ => h v, fun v _ => h v⟩⟩
  have hM' := positive_mass x M B hc hn
  let b := fun v => ((n v).centralizer (π v x) (Subtype.val ⁻¹' (U.level v : Set _))).toReal
  have hb : 0 < ∏ v ∈ R, b v := by
    apply Finset.prod_pos
    intro v _
    have := (n v).centralizerHaar (π v x)
    exact positive_mass _ _ _ (U.compactLevel v) ((U.level v).isOpen.mem_nhds (U.level v).one_mem)
  obtain ⟨ν, hν, heq⟩ := rescale (infinite k G x) A hA ha _ _ hM' hb
  refine ⟨A, ν, hA, hν, ?_⟩
  dsimp only
  rw [he]
  refine ⟨hM', ?_⟩
  rw [heq, Complex.ofReal_mul, Complex.ofReal_prod]

end Langlands.BaseChange.Unitary
