import Langlands.BaseChange.OrdinaryWeylMeasureDecomposition
import Langlands.Group.GL.Blocks
import Mathlib.MeasureTheory.Constructions.Pi

/-! # The Weyl pushforward for a product of general linear groups -/

noncomputable section

namespace Langlands.BaseChange

open GeneralLinear JacquetLanglands MeasureTheory QuotientIntegration Set Topology
open scoped ENNReal NNReal

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace

universe u

variable {F : Type u} [Field F] {n : ℕ} {B : BlockShape n}
  (T : ∀ i : Fin B.length, WeylTorus F (B.size i))

/-- The product of the Weyl conjugation maps of the diagonal blocks. -/
def blockWeylOrbitMap (x : ∀ i, LeftQuotient (T i).val × (T i).regularPoints) :
    B.Levi F :=
  fun i => (T i).ordinaryOrbitMap (x i)

theorem range_blockWeylOrbitMap :
    range (blockWeylOrbitMap T) = univ.pi (fun i => range (T i).ordinaryOrbitMap) := by
  classical
  ext m
  constructor
  · rintro ⟨x, rfl⟩
    exact mem_univ_pi.mpr fun i => ⟨x i, rfl⟩
  · intro hm
    choose x hx using mem_univ_pi.mp hm
    exact ⟨x, funext hx⟩

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [∀ i : Fin B.length, MeasurableSpace (GeneralLinear (B.size i) F)]
  [∀ i : Fin B.length, BorelSpace (GeneralLinear (B.size i) F)]

theorem measurable_blockWeylOrbitMap :
    Measurable (blockWeylOrbitMap T) := by
  apply measurable_pi_iff.mpr
  intro i
  let : SecondCountableTopology (GeneralLinear (B.size i) F) :=
    LocalFieldTopology.generalLinear_secondCountableTopology F (B.size i)
  let : SecondCountableTopology (LeftQuotient (T i).val) :=
    (leftQuotient_isOpenQuotientMap (T i).val).secondCountableTopology
  exact (T i).continuous_ordinaryOrbitMap.measurable.comp (measurable_pi_apply i)

set_option maxHeartbeats 800000 in
/-- The product Weyl map multiplies the restricted product measure by the product of the
rational Weyl orders. -/
theorem map_blockWeylOrbitMap (μ : ∀ i, Measure (GeneralLinear (B.size i) F))
    [∀ i, SigmaFinite (μ i)] (ρ : ∀ i, Measure (LeftQuotient (T i).val × (T i).regularPoints))
    (h : ∀ i, (T i).HasOrdinaryLocalPushforwards (μ i) (ρ i)) :
    (Measure.pi ρ).map (blockWeylOrbitMap T) =
      (∏ i, (Nat.card (T i).RationalWeylGroup : ℝ≥0∞)) •
        (Measure.pi μ).restrict (range (blockWeylOrbitMap T)) := by
  let R (i : Fin B.length) := range (T i).ordinaryOrbitMap
  let c (i : Fin B.length) := (Nat.card (T i).RationalWeylGroup : ℝ≥0∞)
  have hr (i : Fin B.length) : MeasurableSet (R i) :=
    ((T i).isOpen_range_ordinaryOrbitMap (h i)).measurableSet
  have hmap (i : Fin B.length) :
      (ρ i).map (T i).ordinaryOrbitMap = c i • (μ i).restrict (R i) :=
    (T i).map_ordinaryOrbitMap (h i)
  let _ (i : Fin B.length) : SigmaFinite ((ρ i).map (T i).ordinaryOrbitMap) := by
    rw [hmap]
    change SigmaFinite ((Nat.card (T i).RationalWeylGroup : ℝ≥0) • (μ i).restrict (R i))
    infer_instance
  have hm (i : Fin B.length) : Measurable (T i).ordinaryOrbitMap := by
    let : SecondCountableTopology (GeneralLinear (B.size i) F) :=
      LocalFieldTopology.generalLinear_secondCountableTopology F (B.size i)
    let : SecondCountableTopology (LeftQuotient (T i).val) :=
      (leftQuotient_isOpenQuotientMap (T i).val).secondCountableTopology
    exact (T i).continuous_ordinaryOrbitMap.measurable
  change (Measure.pi ρ).map (fun x i => (T i).ordinaryOrbitMap (x i)) = _
  rw [Measure.pi_map_pi (fun i => (hm i).aemeasurable), range_blockWeylOrbitMap]
  refine Measure.pi_eq fun s hs => ?_
  rw [Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (.univ_pi hs),
    ← Set.pi_inter_distrib, Measure.pi_pi, ← Finset.prod_mul_distrib]
  exact Finset.prod_congr rfl fun i _ => by
    rw [hmap, Measure.smul_apply, smul_eq_mul, Measure.restrict_apply (hs i)]

/-- The block Weyl pushforward restricted to the preimage of a measurable set in the Levi. -/
def BlockWeylOrbitMeasureStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n : ℕ) (B : BlockShape n)
    [∀ i : Fin B.length, MeasurableSpace (GeneralLinear (B.size i) F)]
    [∀ i : Fin B.length, BorelSpace (GeneralLinear (B.size i) F)]
    (T : ∀ i : Fin B.length, WeylTorus F (B.size i))
    (μ : ∀ i, Measure (GeneralLinear (B.size i) F)) [∀ i, SigmaFinite (μ i)]
    (ρ : ∀ i, Measure (LeftQuotient (T i).val × (T i).regularPoints)),
    (∀ i, (T i).HasOrdinaryLocalPushforwards (μ i) (ρ i)) →
    ∀ A : Set (B.Levi F), MeasurableSet A →
      ((Measure.pi ρ).restrict (blockWeylOrbitMap T ⁻¹' A)).map (blockWeylOrbitMap T) =
        (∏ i, (Nat.card (T i).RationalWeylGroup : ℝ≥0∞)) •
          (Measure.pi μ).restrict (A ∩ range (blockWeylOrbitMap T))

theorem blockWeylOrbitMeasure : BlockWeylOrbitMeasureStatement.{u} := by
  intro F _ _ _ _ n B _ _ T μ _ ρ h A hA
  rw [← Measure.restrict_map (measurable_blockWeylOrbitMap T) hA,
    map_blockWeylOrbitMap T μ ρ h, Measure.restrict_smul, Measure.restrict_restrict hA]

end Langlands.BaseChange
