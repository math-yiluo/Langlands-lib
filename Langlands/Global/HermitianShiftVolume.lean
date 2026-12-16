import Langlands.Global.HermitianNullTransversals

/-! # Change of the finite shift volume under a rational multiplier -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxRecDepth 4096
set_option maxHeartbeats 900000

open Langlands.Shimura Module Set Metric MeasureTheory MeasureTheory.Measure
open scoped TensorProduct ENNReal NNReal

namespace Langlands.Global.WeilSiegel

/-- The mass of a finite positive transversal determines the Haar normalization
under a continuous additive automorphism preserving the subgroup. -/
theorem IsFiniteAddTransversal.measurePreserving {G : Type*} [AddCommGroup G]
    [TopologicalSpace G] [IsTopologicalAddGroup G] [T2Space G] [LocallyCompactSpace G]
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
    [μ.IsAddHaarMeasure] {Γ : AddSubgroup G} [Countable Γ] {U : Set G}
    (h : IsFiniteAddTransversal Γ μ U) (T : G ≃ₜ+ G) (ht : ∀ x, x ∈ Γ ↔ T x ∈ Γ) :
    MeasurePreserving T μ μ := by
  let E : Γ ≃ Γ := T.toAddEquiv.toEquiv.subtypeEquiv ht
  have hs : IsAddFundamentalDomain Γ U μ :=
    IsAddFundamentalDomain.mk' h.measurable.nullMeasurableSet h.unique
  have hp : IsAddFundamentalDomain Γ (T ⁻¹' U) μ := by
    apply IsAddFundamentalDomain.mk' (h.measurable.preimage T.continuous.measurable).nullMeasurableSet
    intro x
    have he (γ : Γ) : γ +ᵥ x ∈ T ⁻¹' U ↔ (E γ : G) + T x ∈ U := by
      change T ((γ : G) + x) ∈ U ↔ _
      rw [map_add]; rfl
    obtain ⟨γ,hγ,hu⟩ := h.unique (T x)
    refine ⟨E.symm γ,(he _).mpr (by rwa [E.apply_symm_apply]),fun δ hδ => ?_⟩
    exact E.eq_symm_apply.mpr (hu _ ((he δ).mp hδ))
  have : (μ.map T).IsAddHaarMeasure := T.isAddHaarMeasure_map μ
  obtain ⟨c,hm⟩ : ∃ c : ℝ≥0, μ.map T = c • μ := ⟨_,isAddLeftInvariant_eq_smul _ _⟩
  have hmU : μ.map T U = μ U := (Measure.map_apply T.continuous.measurable h.measurable).trans
    (hp.measure_eq hs)
  rw [hm, Measure.smul_apply, ENNReal.smul_def, smul_eq_mul, ENNReal.mul_eq_right h.positive h.finite] at hmU
  have hc : c = 1 := by exact_mod_cast hmU
  exact ⟨T.continuous.measurable, by rw [hm,hc,one_smul]⟩

variable {B : Type} [Ring B] [Algebra ℚ B]
variable [Module.Finite ℚ B]
local notation "A" => ℝ ⊗[ℚ] B
local notation "Af" => FiniteAdeles ℚ
local notation "Bf" => Af ⊗[ℚ] B
private local instance : TopologicalSpace A := moduleTopology ℝ A
private local instance : IsModuleTopology ℝ A := ⟨rfl⟩
private local instance : NormedRing A := BaseChange.finiteAlgebraNormedRing ℝ A
private local instance : NormedAlgebra ℝ A := BaseChange.finiteAlgebraNormedAlgebra ℝ A
private local instance : MeasurableSpace A := borel A
private local instance : BorelSpace A := ⟨rfl⟩
private local instance : TopologicalSpace Bf := moduleTopology Af Bf
private local instance : IsModuleTopology Af Bf := ⟨rfl⟩
private local instance : IsTopologicalRing Bf := IsModuleTopology.isTopologicalRing Af Bf
private local instance : MeasurableSpace Bf := borel _
private local instance : BorelSpace Bf := ⟨rfl⟩
private local instance : T2Space Af := t2Space_finiteAdeles ℚ
private local instance : LocallyCompactSpace Af := finiteAdeles_locallyCompactSpace ℚ
private local instance : SecondCountableTopology Af := finiteAdeles_secondCountableTopology ℚ

private def finiteCoordinates : Bf ≃ₜ (Fin (finrank ℚ B) → Af) :=
  let e := ((Module.finBasis ℚ B).baseChange Af).equivFun
  ⟨e.toEquiv, IsModuleTopology.continuous_of_linearMap e.toLinearMap,
    IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap⟩

private local instance : T2Space Bf := (finiteCoordinates (B := B)).symm.t2Space
private local instance : LocallyCompactSpace Bf :=
  (finiteCoordinates (B := B)).isClosedEmbedding.locallyCompactSpace
private local instance : SecondCountableTopology Bf :=
  (finiteCoordinates (B := B)).secondCountableTopology
local notation "P" => (A × Bf)
local notation "Λ" => AddMonoidHom.range (frameShiftDiagonal (B := B))

/-- Diagonal left multiplication by a rational unit on the adelic shift space. -/
def frameShiftMultiplier (u : Bˣ) : P ≃ₜ+ P := by
  let j : B →ₐ[ℚ] P := Algebra.TensorProduct.includeRight.prod Algebra.TensorProduct.includeRight
  exact {
    toFun := fun x => j u.val * x
    invFun := fun x => j (↑u⁻¹ : B) * x
    left_inv := fun x => by dsimp only; rw [← mul_assoc, ← map_mul, Units.inv_mul, map_one, one_mul]
    right_inv := fun x => by dsimp only; rw [← mul_assoc, ← map_mul, Units.mul_inv, map_one, one_mul]
    map_add' := fun _ _ => mul_add _ _ _
    continuous_toFun := continuous_const.mul continuous_id
    continuous_invFun := continuous_const.mul continuous_id }

theorem measurePreserving_frameShiftMultiplier (u : Bˣ) (μ : Measure P) [μ.IsAddHaarMeasure] :
    MeasurePreserving (frameShiftMultiplier u) μ μ := by
  let : DiscreteTopology Λ := SetLike.isDiscrete_iff_discreteTopology.mp isDiscrete_frameShiftDiagonal
  let : Countable Λ := TopologicalSpace.separableSpace_iff_countable.mp inferInstance
  obtain ⟨U,hU⟩ := exists_frameShiftTransversal μ
  apply hU.measurePreserving
  have step (v : Bˣ) {x : P} (hx : x ∈ Λ) : frameShiftMultiplier v x ∈ Λ := by
    obtain ⟨b,rfl⟩ := hx
    let j : B →ₐ[ℚ] P := Algebra.TensorProduct.includeRight.prod Algebra.TensorProduct.includeRight
    exact ⟨v.val * b, map_mul j v.val b⟩
  intro x
  refine ⟨step u, fun hx => ?_⟩
  have he : frameShiftMultiplier u⁻¹ (frameShiftMultiplier u x) = x :=
    (frameShiftMultiplier u).symm_apply_apply x
  exact he ▸ step u⁻¹ hx

/-- Taking the preimage by the finite multiplier scales volume by the absolute
real determinant, for any additive Haar measure and any set of shifts. -/
theorem finite_frameShift_volume (a : B) (ha : IsUnit a) (dp : Measure Bf)
    [dp.IsAddHaarMeasure] (I : Set Bf) :
    dp {x | (1 ⊗ₜ[ℚ] a : Bf) * x ∈ I} =
      ENNReal.ofReal |LinearMap.det (LinearMap.mulLeft ℝ (1 ⊗ₜ[ℚ] a : A))| * dp I := by
  let dx : Measure A := addHaar
  let μ := dx.prod dp
  let : μ.IsAddHaarMeasure := Measure.prod.instIsAddHaarMeasure _ _
  let T := frameShiftMultiplier ha.unit
  let J := LinearMap.mulLeft ℝ (1 ⊗ₜ[ℚ] a : A)
  let C : Set A := ball 0 1
  let D := {x : Bf | (1 ⊗ₜ[ℚ] a : Bf) * x ∈ I}
  have hj : Function.Injective J :=
    fun _ _ h => (ha.map (Algebra.TensorProduct.includeRight : B →ₐ[ℚ] A)).mul_left_cancel h
  have he : T ⁻¹' ((J '' C) ×ˢ I) = C ×ˢ D := by
    ext x
    change (J x.1 ∈ J '' C ∧ x.2 ∈ D) ↔ (x.1 ∈ C ∧ x.2 ∈ D)
    rw [hj.mem_set_image]
  have hm : μ (T ⁻¹' ((J '' C) ×ˢ I)) = μ.map T ((J '' C) ×ˢ I) :=
     (T.toHomeomorph.isClosedEmbedding.measurableEmbedding.map_apply μ ((J '' C) ×ˢ I)).symm
  have ht : μ.map T = μ := (measurePreserving_frameShiftMultiplier ha.unit μ).map_eq
  rw [ht,he] at hm
  change dx.prod dp (C ×ˢ D) = dx.prod dp ((J '' C) ×ˢ I) at hm
  rw [prod_prod,prod_prod,addHaar_image_linearMap,mul_comm _ (dx C),mul_assoc] at hm
  exact (ENNReal.mul_right_inj (measure_ball_pos dx 0 one_pos).ne' measure_ball_ne_top).mp hm

end Langlands.Global.WeilSiegel
