import Langlands.Endoscopy.GenericIntertwining.ArchimedeanInversionDeterminant
import Langlands.Geometry.Manifold.LinearLieGroup.CompactMaximalTorus
import Langlands.Representation.RealReductive.NilradicalConjugationHaar

/-! # Haar character on the inversion subgroup in the linear realization -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift

open Langlands.RealReductive Langlands.LinearLieGroup MeasureTheory

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q : ParabolicPair R} (w : WeylLift P Q)

/-- The part of the target radical carried to the opposite source radical,
in the linear realization. -/
def reverseUnits : Subgroup 𝔸ˣ :=
  Q.contractUnits ⊓ P.oppositePair.contractUnits.comap
    (MulAut.conj (R.toUnits w.rep⁻¹)).toMonoidHom

theorem mem_reverseUnits (u : 𝔸ˣ) :
    u ∈ w.reverseUnits ↔ u ∈ Q.contractUnits ∧
      R.toUnits w.rep⁻¹ * u * (R.toUnits w.rep⁻¹)⁻¹ ∈ P.oppositePair.contractUnits := Iff.rfl

theorem toUnits_mem_reverseUnits (n : G) :
    R.toUnits n ∈ w.reverseUnits ↔ n ∈ Q.nilradicalSubgroup ∧
      w.rep⁻¹ * n * w.rep ∈ P.oppositePair.nilradicalSubgroup := by
  rw [w.mem_reverseUnits, ← map_inv, inv_inv, ← map_mul, ← map_mul,
    Q.toUnits_mem_contractUnits_iff, P.oppositePair.toUnits_mem_contractUnits_iff]

theorem isClosed_reverseUnits : IsClosed (w.reverseUnits : Set 𝔸ˣ) :=
  Q.isClosed_contractUnits.inter (P.oppositePair.isClosed_contractUnits.preimage
    (show Continuous (fun u : 𝔸ˣ => R.toUnits w.rep⁻¹ * u * (R.toUnits w.rep⁻¹)⁻¹) by fun_prop))

theorem lieSubmodule_reverseUnits :
    lieSubmodule w.reverseUnits w.isClosed_reverseUnits = w.reverseSpace := by
  ext X
  rw [mem_lieSubmodule, reverseSpace, Submodule.mem_inf, Submodule.mem_comap,
    ← P.nilradical_oppositePair, ← Q.lieSubmodule_contractUnits,
    ← P.oppositePair.lieSubmodule_contractUnits, mem_lieSubmodule, mem_lieSubmodule]
  simp only [w.mem_reverseUnits, forall_and]
  refine and_congr_right fun _ => forall_congr' fun t => ?_
  rw [← map_smul, R.ad_apply, expUnit_conj]

theorem isExpLieAlgebra_reverseUnits : IsExpLieAlgebra w.reverseUnits w.reverseSpace := by
  rw [← w.lieSubmodule_reverseUnits]
  exact isExpLieAlgebra_of_isClosed _ _

theorem conj_mem_sourceLevi (z : Q.leviSubgroup) :
    w.rep⁻¹ * (z : G) * w.rep ∈ P.leviSubgroup := by
  intro X hX
  have hm : R.ad w.rep X ∈ Q.splitPart := by
    rw [← show (w.split.symm ⟨X,hX⟩ : 𝔸) = R.ad w.rep X from w.split_symm_eq_ad _]
    exact (w.split.symm _).property
  rw [R.ad_mul, R.ad_mul, z.property _ hm, ← R.ad_mul, inv_mul_cancel, R.ad_one]

theorem toUnits_normalizes_reverseUnits (z : Q.leviSubgroup) :
    R.toUnits z ∈ Subgroup.normalizer (w.reverseUnits : Set 𝔸ˣ) := by
  let y : P.oppositePair.leviSubgroup := ⟨_, w.conj_mem_sourceLevi z⟩
  apply Subgroup.mem_normalizer_iff.mpr
  intro u
  rw [w.mem_reverseUnits, w.mem_reverseUnits]
  refine and_congr (Subgroup.mem_normalizer_iff.mp (Q.toUnits_mem_normalizer_contractUnits z) u)
    ((Subgroup.mem_normalizer_iff.mp (P.oppositePair.toUnits_mem_normalizer_contractUnits y)
      (R.toUnits w.rep⁻¹ * u * (R.toUnits w.rep⁻¹)⁻¹)).trans ?_)
  have hy : R.toUnits y = R.toUnits w.rep⁻¹ * R.toUnits z * (R.toUnits w.rep⁻¹)⁻¹ := by
    change R.toUnits (w.rep⁻¹ * (z : G) * w.rep) = _
    rw [map_mul, map_mul, ← map_inv, inv_inv]
  rw [hy]
  group

/-- Levi conjugation on the linear realization of the inversion subgroup. -/
def reverseConj (z : Q.leviSubgroup) : w.reverseUnits ≃ₜ* w.reverseUnits :=
  HaarModulus.normalizerConj _ ⟨_, w.toUnits_normalizes_reverseUnits z⟩

theorem reverseConj_apply (z : Q.leviSubgroup) (u : w.reverseUnits) :
    (w.reverseConj z u : 𝔸ˣ) = R.toUnits z * u * (R.toUnits z)⁻¹ := rfl

/-- The derivative of the Levi action as an endomorphism of the inversion space. -/
def reverseAd (z : Q.leviSubgroup) : Module.End ℝ w.reverseSpace :=
  (w.isExpLieAlgebra_reverseUnits.normalizerAdjoint _ (w.toUnits_normalizes_reverseUnits z)).toLinearMap

theorem reverseAd_apply (z : Q.leviSubgroup) (X : w.reverseSpace) :
    (w.reverseAd z X : 𝔸) = R.ad z X := (R.ad_apply _ _).symm

/-- Determinant of the action on the reversed root spaces. -/
def reverseDet : Q.leviSubgroup →* ℝ where
  toFun z := (w.reverseAd z).det
  map_one' := by
    have h : w.reverseAd 1 = 1 := by
      apply LinearMap.ext
      intro X
      apply Subtype.ext
      rw [w.reverseAd_apply, Subgroup.coe_one, R.ad_one, Module.End.one_apply]
    rw [h, map_one]
  map_mul' z t := by
    have h : w.reverseAd (z * t) = w.reverseAd z * w.reverseAd t := by
      apply LinearMap.ext
      intro X
      apply Subtype.ext
      rw [Module.End.mul_apply, w.reverseAd_apply, w.reverseAd_apply, w.reverseAd_apply,
        Subgroup.coe_mul, R.ad_mul]
    rw [h, map_mul]

theorem continuous_reverseDet : Continuous w.reverseDet := by
  let b := Module.finBasis ℝ w.reverseSpace
  have h : (w.reverseDet : Q.leviSubgroup → ℝ) =
      fun z => (LinearMap.toMatrix b b (w.reverseAd z)).det :=
    funext fun z => (LinearMap.det_toMatrix b _).symm
  rw [h]
  refine Continuous.matrix_det (continuous_pi fun i => continuous_pi fun j => ?_)
  simp only [LinearMap.toMatrix_apply]
  have hu : Continuous (fun z : Q.leviSubgroup => R.toUnits (z : G)) :=
    R.isEmbedding.continuous.comp continuous_subtype_val
  have hz : Continuous fun z : Q.leviSubgroup => w.reverseAd z (b j) := by
    apply continuous_induced_rng.mpr
    simp only [Function.comp_def, w.reverseAd_apply, R.ad_apply]
    exact ((Units.continuous_val.comp hu).mul continuous_const).mul
      (Units.continuous_coe_inv.comp hu)
  exact (b.coord i).continuous_of_finiteDimensional.comp hz

theorem abs_reverseDet_zeroLevi (m : Q.zeroLeviSubgroup) :
    |w.reverseDet ⟨m, m.property.1⟩| = 1 := by
  let χ := w.reverseDet.toHomUnits
  have hc : Continuous χ := by
    refine Units.continuous_iff.2 ⟨w.continuous_reverseDet, ?_⟩
    have he : (fun z => (((χ z)⁻¹ : ℝˣ) : ℝ)) = fun z => w.reverseDet z⁻¹ :=
      funext fun z => by rw [← map_inv]; rfl
    rw [he]
    exact w.continuous_reverseDet.comp continuous_inv
  have hs := congrArg Units.val (m.property.2 χ hc)
  apply (pow_eq_one_iff_of_nonneg (abs_nonneg _) two_ne_zero).mp
  rw [sq_abs]
  rw [Units.val_pow_eq_pow_val, Units.val_one] at hs
  exact hs

theorem haarChar_reverseConj (m : Q.zeroLeviSubgroup) (H : Q.splitPart) :
    letI : LocallyCompactSpace w.reverseUnits := w.isExpLieAlgebra_reverseUnits.locallyCompactSpace
    letI : MeasurableSpace w.reverseUnits := borel w.reverseUnits
    haveI : BorelSpace w.reverseUnits := ⟨rfl⟩
    (mulEquivHaarChar (w.reverseConj (⟨m, m.property.1⟩ * Q.splitPartExp H)) : ℝ) =
      Real.exp (Q.rho H - P.rho (w.split H)) := by
  let z : Q.leviSubgroup := ⟨m, m.property.1⟩ * Q.splitPartExp H
  have h : w.reverseDet (Q.splitPartExp H) = Real.exp (Q.rho H - P.rho (w.split H)) :=
    w.det_reverseSpace H _ (w.reverseAd_apply _)
  refine (w.isExpLieAlgebra_reverseUnits.mulEquivHaarChar_normalizerConj _
    (w.toUnits_normalizes_reverseUnits z)).trans ?_
  change |w.reverseDet (⟨m, m.property.1⟩ * Q.splitPartExp H)| = _
  rw [map_mul, abs_mul, w.abs_reverseDet_zeroLevi, one_mul, h, abs_of_pos (Real.exp_pos _)]

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.WeylLift
