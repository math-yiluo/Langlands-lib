import Langlands.AbelianScheme.PolarizedFiniteLevel.RationalIsoPolarizationPullbackStatement
import Langlands.AbelianScheme.MultiplicationIsogenyProof
import Langlands.AbelianScheme.TorsionSpecialization
import Langlands.AlgebraicGeometry.Picard.DualIntegralInverse
import Langlands.AlgebraicGeometry.Picard.DualPullbackPolarization
import Langlands.GroupScheme.FieldFiniteKernelHomIsogeny

/-! # Rational pullback of polarizations between abelian varieties -/

open CategoryTheory AlgebraicGeometry

universe u

set_option autoImplicit false
set_option maxHeartbeats 1000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.AbelianScheme

/-- An integral inverse up to nonzero integer multiplication makes a homomorphism
of abelian varieties an isogeny, even in characteristic dividing the multiplier. -/
theorem isIsogeny_of_inverse_multiple {k : Type u} [Field k]
    {A B : AbelianScheme (Spec (CommRingCat.of k))} (g : A ⟶ B) (h : B ⟶ A)
    {m : ℤ} (hm : m ≠ 0) (hA : g ≫ h = m • 𝟙 A) (hB : h ≫ g = m • 𝟙 B) :
    IsIsogeny g := by
  have : IsFinite (hom g ≫ hom h) := by
    rw [← hom_comp, hA]
    exact (isIsogeny_multiplication_of_statement GroupScheme.multiplicationIsogeny A m hm).1
  have : IsSeparated (hom h ≫ A.X.hom) := by
    rw [Over.w]
    infer_instance
  have : IsSeparated (hom h) := IsSeparated.of_comp _ A.X.hom
  have hg : IsFinite (hom g) := IsFinite.of_comp _ (hom h)
  have : Surjective (hom h ≫ hom g) := by
    rw [← hom_comp, hB]
    exact (isIsogeny_multiplication_of_statement GroupScheme.multiplicationIsogeny B m hm).2.2
  exact GroupScheme.HomIsogeny.isIsogeny_of_finite_kernel_of_surjective_of_field
    (groupHom g) A.proper B.smooth B.geometricallyConnected inferInstance
    (MorphismProperty.of_isPullback (kernel_isPullback_scheme g) hg)
    (Surjective.of_comp (hom h) (hom g))

namespace PolarizedFiniteLevel

open Langlands.AlgebraicGeometry.Picard

/-- Pull back a rational polarization along an isomorphism in the rationalized category. -/
theorem rationalIsoPolarizationPullback : RationalIsoPolarizationPullbackStatement.{u} := by
  intro k _ _ P A B WA WB e f hf
  obtain ⟨n, lam, hn, hlam, heq⟩ := hf
  let d := Rationalization.integralIsoData e
  let a : Rationalization.IntegralInverseData A B :=
    ⟨d.homDenom * d.invDenom, mul_ne_zero d.homDenom_ne_zero d.invDenom_ne_zero,
      d.hom, d.inv, d.hom_inv, d.inv_hom⟩
  let b := dualIntegralInverseData P.preservation P.composition P.unitCoherence
    P.associativity P.comparison P.symmetry P.stability WA.hasDual WB.hasDual WA.geometry WB.geometry
    WA.inverseBundle WA.evaluation WB.inverseBundle WB.evaluation
    (relativeDualSchemeMapAdditivity P.preservation P.stability _ A A WA.hasDual WA.hasDual)
    (relativeDualSchemeMapAdditivity P.preservation P.stability _ B B WB.hasDual WB.hasDual) a
  have hg := isIsogeny_of_inverse_multiple a.hom a.inv a.multiple_ne_zero a.hom_inv a.inv_hom
  have hdual := isIsogeny_of_inverse_multiple b.inv b.hom b.multiple_ne_zero b.inv_hom b.hom_inv
  let r := (d.homDenom * d.homDenom).toNat
  have hd : 0 < d.homDenom * d.homDenom := mul_self_pos.mpr d.homDenom_ne_zero
  have hr : 0 < r := by omega
  refine ⟨r * n, d.hom ≫ lam ≫ WA.map P WB d.hom, Nat.mul_pos hr hn, ?_, ?_⟩
  · exact isPolarization_integralDualPullbackHom P.preservation P.square P.universality
      P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.stability
      WA.hasDual WB.hasDual WA.geometry WB.geometry WA.inverseBundle WA.evaluation WB.inverseBundle
      WB.evaluation d.hom hg hdual lam hlam
  · have he : homToHom0 d.hom = (d.homDenom : ℚ) • e.hom := by
      rw [Int.cast_smul_eq_zsmul]
      exact d.ofHom_hom
    have hrq : (r : ℚ) = (d.homDenom : ℚ) * d.homDenom := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hd.le, Int.cast_mul]
    rw [← comp0_homToHom0, ← comp0_homToHom0, ← DualWitness.rationalMap_ofHom P WA WB d.hom,
      ← comp0_assoc, he, heq, Nat.cast_mul, hrq]
    simp only [DualWitness.rationalPullback, map_smul, LinearMap.smul_apply, smul_smul,
      mul_left_comm, mul_comm]

end PolarizedFiniteLevel
end Langlands.AbelianScheme
