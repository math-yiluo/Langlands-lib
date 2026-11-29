import Langlands.Algebra.BrauerComparison.AbsoluteComparison
import Langlands.GroupScheme.Rational.CentralNormOneCocycleLift

/-! # The Brauer representative of a cubic norm-one central defect -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry groupCohomology
open scoped TensorProduct CategoryTheory.MonObj

namespace Langlands.GroupScheme.IsCentralIsogeny

open Langlands.Brauer Langlands.BrauerComparison
open Langlands.ClassFieldTheory.Local
open Langlands.ClassFieldTheory.Global.TensorUnitShapiro

attribute [local instance] Classical.decEq

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

variable {F B L : Type u} [Field F] [Field B] [Field L]
  [Algebra F B] [FiniteDimensional F B] [Algebra F L] [FiniteDimensional F L] [IsGalois F L]
  {G H : GroupScheme (Spec (CommRingCat.of F))} {f : G ⟶ H}
  (hf : IsCentralIsogeny f) {ξ : Cocycle H (GaloisCocycle.cover F L)} (d : hf.GaloisLift ξ)

omit [FiniteDimensional F L] [IsGalois F L] in
/-- The tensor-unit cohomology class of a norm-one torsion defect is killed by
its torsion exponent. -/
theorem nsmul_kernelTensorObstruction_normOne_eq_zero (n : ℕ)
    (e : kernel f ≅ WeilGm.normOneTorsion F B n) :
    n • hf.kernelTensorObstruction (kernelNormOneToWeil n e) d = 0 := by
  unfold kernelTensorObstruction
  rw [← map_nsmul, ← (H2π (tensorUnitRepresentation F B L)).hom.map_zero]
  apply congrArg (H2π (tensorUnitRepresentation F B L)).hom
  apply Subtype.ext
  funext p
  change Additive.ofMul (hf.kernelTensorDefect (kernelNormOneToWeil n e) d p ^ n) = Additive.ofMul 1
  exact congrArg Additive.ofMul (kernelTensorUnitMap_pow_eq_one n e L (d.defect p))

variable [Algebra B L] [IsScalarTower F B L] [Algebra.IsSeparable F B]

include hf d in
/-- The Shapiro image of the tensor-unit obstruction is represented by an
actual central simple algebra over the coefficient field. For a two-torsion
kernel this algebra has Brauer class killed by two. -/
theorem exists_BrauerRepresentative_normOneTwoTorsion
    (e : kernel f ≅ WeilGm.normOneTorsion F B 2) :
    letI : IsGalois B L := IsGalois.tower_top_of_isGalois F B L
    letI : FiniteDimensional B L := FiniteDimensional.right F B L
    ∃ (A : CSA.{u, u} B) (j : L ⊗[B] A ≃ₐ[L] Matrix (Gal(L/B)) (Gal(L/B)) L),
      2 • classOf A = 0 ∧ relativeClass j =
        (cohomologyIso F B L 2).hom (hf.kernelTensorObstruction (kernelNormOneToWeil 2 e) d) := by
  classical
  let : IsGalois B L := IsGalois.tower_top_of_isGalois F B L
  let : FiniteDimensional B L := FiniteDimensional.right F B L
  let x := (cohomologyIso F B L 2).hom (hf.kernelTensorObstruction (kernelNormOneToWeil 2 e) d)
  obtain ⟨A, j, hj⟩ := exists_relativeClass_eq (K := B) (L := L) x
  refine ⟨A, j, ?_, hj⟩
  let Ω := SeparableClosure B
  let i : L →ₐ[B] Ω := IsSepClosed.lift
  let : Algebra L Ω := i.toRingHom.toAlgebra
  let : IsScalarTower B L Ω := IsScalarTower.of_algHom i
  have hx : 2 • x = 0 := by
    dsimp only [x]
    rw [← map_nsmul, hf.nsmul_kernelTensorObstruction_normOne_eq_zero d 2 e, map_zero]
  apply (brauerContinuousEquiv B Ω).injective
  rw [map_nsmul, map_zero, brauerContinuousEquiv_at_chart B Ω A L j, hj, ← map_nsmul, hx, map_zero]

end Langlands.GroupScheme.IsCentralIsogeny
