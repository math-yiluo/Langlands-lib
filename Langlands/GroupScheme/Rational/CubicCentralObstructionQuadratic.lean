import Langlands.Algebra.CubicBrauerQuadraticSplitting
import Langlands.GroupScheme.Rational.NormOneObstructionLiftAfterBaseChange
import Langlands.ClassFieldTheory.Global.FundamentalClassReduction

/-! # Quadratic vanishing of the cubic norm-one central obstruction -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry IntermediateField NumberField groupCohomology
open scoped TensorProduct

namespace Langlands.GroupScheme.IsCentralIsogeny

open Langlands.Brauer Langlands.BrauerComparison Langlands.CentralSimple
open Langlands.ClassFieldTheory.Local Langlands.ClassFieldTheory.Global
open Langlands.ClassFieldTheory.Global.TensorUnitShapiro

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 120000

attribute [local instance] Classical.decEq

variable {F : Type u} [Field F] [NumberField F]
  {B D₀ : IntermediateField F (SeparableClosure F)} [FiniteDimensional F B] [FiniteDimensional F D₀]
  {L : Type u} [Field L] [Algebra F L] [FiniteDimensional F L] [IsGalois F L]
  [Algebra B L] [IsScalarTower F B L]
  {G H : GroupScheme (Spec (CommRingCat.of F))} {f : G ⟶ H}
  (hf : IsCentralIsogeny f) {ξ : Cocycle H (GaloisCocycle.cover F L)} (d : hf.GaloisLift ξ)
  (hB : Module.finrank F B = 3) (j : kernel f ≅ WeilGm.normOneTorsion F B 2)

include hf d hB j in
/-- A cubic norm-one two-torsion obstruction disappears over a totally imaginary
quadratic field which can be chosen disjoint from a specified finite field.
On a finite Galois covering field over the quadratic base, the actual cocycle
lifts through the central isogeny. -/
theorem exists_quadratic_lift_of_cubicNormOneTwoTorsion :
    ∃ Q : IntermediateField F (SeparableClosure F), FiniteDimensional F Q ∧ IsGalois F Q ∧
      Module.finrank F Q = 2 ∧ IsTotallyComplex Q ∧ Q.LinearDisjoint D₀ ∧
      ∃ (N : Type u) (_ : Field N) (_ : Algebra Q N) (_ : FiniteDimensional Q N) (_ : IsGalois Q N)
        (_ : Algebra F N) (_ : IsScalarTower F Q N) (_ : Algebra L N) (_ : IsScalarTower F L N)
        (α : Cocycle ((GroupScheme.baseChange (algebraBaseMap F Q)).obj G) (GaloisCocycle.cover Q N)),
        α.map ((GroupScheme.baseChange (algebraBaseMap F Q)).map f) =
          GaloisCocycle.scalarExtension (K := Q) (M := N) ξ := by
  classical
  let : IsGalois B L := IsGalois.tower_top_of_isGalois F B L
  let : FiniteDimensional B L := FiniteDimensional.right F B L
  obtain ⟨A, c, hA, hc⟩ := hf.exists_BrauerRepresentative_normOneTwoTorsion d j
  obtain ⟨Q, hfd, hGQ, hdeg, htc, hdisj, hs⟩ :=
    exists_totallyComplex_quadratic_disjoint_splitting_cubic F B D₀ hB A hA
  refine ⟨Q, hfd, hGQ, hdeg, htc, hdisj, ?_⟩
  let : FiniteDimensional F Q := hfd
  let : IsGalois F Q := hGQ
  let : NumberField L := NumberField.of_module_finite F L
  let : NumberField Q := NumberField.of_module_finite F Q
  let C := B ⊔ Q
  let iQ : Q →ₐ[F] C := IntermediateField.inclusion le_sup_right
  let iB : B →ₐ[F] C := IntermediateField.inclusion le_sup_left
  let : Algebra Q C := iQ.toRingHom.toAlgebra
  let : Module Q C := Algebra.toModule
  let : Algebra B C := iB.toRingHom.toAlgebra
  let : IsScalarTower F Q C := IsScalarTower.of_algHom iQ
  let : IsScalarTower F B C := IsScalarTower.of_algHom iB
  have hQB : Q.LinearDisjoint B := IntermediateField.LinearDisjoint.of_finrank_coprime (by
    rw [hdeg, hB]
    decide)
  let f₀ : Q ⊗[F] B ≃ₐ[F] C :=
    ((linearDisjoint_iff'.mp hQB).mulMap).trans
      (Subalgebra.equivOfEq _ _ ((sup_toSubalgebra_of_left Q B).symm.trans (by rw [sup_comm])))
  have h₀ (q : Q) (b : B) : (f₀ (q ⊗ₜ[F] b) : SeparableClosure F) =
      (q : SeparableClosure F) * (b : SeparableClosure F) := rfl
  let e : Q ⊗[F] B ≃ₐ[Q] C := AlgEquiv.ofRingEquiv (f := f₀.toRingEquiv) fun x => by
    apply Subtype.ext
    change (f₀ (x ⊗ₜ[F] (1 : B)) : SeparableClosure F) = (x : SeparableClosure F)
    rw [h₀, IntermediateField.coe_one, mul_one]
  have he (x : B) : e ((1 : Q) ⊗ₜ[F] x) = algebraMap B C x := by
    apply Subtype.ext
    change (f₀ ((1 : Q) ⊗ₜ[F] x) : SeparableClosure F) = (x : SeparableClosure F)
    rw [h₀, IntermediateField.coe_one, one_mul]
  let : FiniteDimensional Q C := FiniteDimensional.right F Q C
  have hdegC : Module.finrank Q C = 3 := by
    have h := hQB.finrank_sup
    rw [sup_comm, hdeg, hB] at h
    have hmul := Module.finrank_mul_finrank F Q C
    change Module.finrank F C = _ at h
    rw [hdeg, h] at hmul
    omega
  obtain ⟨M, _, _, _, _, _, _, _, _⟩ := FundamentalClass.exists_galois_tower F L Q
  let : FiniteDimensional F M := Module.Finite.of_restrictScalars_finite ℚ F M
  let : FiniteDimensional Q M := FiniteDimensional.right F Q M
  let : IsGalois Q M := IsGalois.tower_top_of_isGalois F Q M
  let : Algebra B M := Algebra.compHom M (algebraMap B L)
  let : IsScalarTower B L M := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower F B M := IsScalarTower.to₁₂₄ F B L M
  let i : C →ₐ[Q] M := (AlgHom.liftEquiv F Q B M (IsScalarTower.toAlgHom F B M)).comp e.symm.toAlgHom
  let : Algebra C M := i.toRingHom.toAlgebra
  let : IsScalarTower Q C M := IsScalarTower.of_algHom i
  let : IsScalarTower B C M := IsScalarTower.of_algebraMap_eq fun x => by
    change algebraMap B M x = i (algebraMap B C x)
    rw [← he, show i (e ((1 : Q) ⊗ₜ[F] x)) = _ from congrArg
      (AlgHom.liftEquiv F Q B M (IsScalarTower.toAlgHom F B M)) (e.symm_apply_apply _)]
    rw [AlgHom.liftEquiv_tmul, one_smul]
    rfl
  have hs' : IsSplit (Brauer.baseChange C A) := hs
  have hz : H2π _ (transferNormOneDefectCocycle (M := M) hf d 2 j e) = 0 := by
    apply (cohomologyIso Q C M 2).toLinearEquiv.injective
    rw [map_zero]
    change (cohomologyIso Q C M 2).hom
      (H2π _ (transferNormOneDefectCocycle (M := M) hf d 2 j e)) = 0
    rw [hf.shapiro_transferNormOneDefectCocycle (M := M) d 2 j e he, ← hc,
      ← relativeClass_baseChangeSplittingChart C M c]
    obtain ⟨m, hm, ⟨a⟩⟩ := hs'
    let : Nonempty (Fin m) := Fin.pos_iff_nonempty.mp hm
    exact (relativeClass_eq_of_indices _ (splitPresentationChart (L := M) a)).trans
      (relativeClass_eq_zero_of_split _ a)
  exact hf.exists_lift_of_transferNormOneDefectCocycle_eq_zero d j e hdegC hz

end Langlands.GroupScheme.IsCentralIsogeny
