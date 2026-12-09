import Langlands.Cohomology.ArtinComparison.ComplexAnalyticSectionSupport
import Langlands.Cohomology.ArtinComparison.ComplexHolomorphicLocalStalk
import Langlands.Cohomology.ArtinComparison.ProjectiveHyperplaneAnalyticSection
import StacksFrontier.Algebra.Category.ModuleCat.Sheaf.InvertibleRankOneLocal

/-! # Kernel and cokernel of an analytic hyperplane multiplication -/

noncomputable section

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
open AlgebraicGeometry.SheafOfModules
open Stacks.SheafOfModules.KFlatStalkCriterion
open Stacks.SheafOfModules.TensorStalkRingedSpace (ringStalk)

namespace Langlands.Cohomology.ArtinComparison

local notation "P" n => complexProjectiveSpace n complexBasePoint
local notation "𝒪[" n "]" => complexHolomorphicRings (P n)
local notation "St[" n ", " x "]" => stalkFunctor (𝒪[n]) x

private abbrev projectiveStalkRing (n : ℕ) (x : complexPoints (P n)) : RingCat :=
  TopCat.Presheaf.stalk (complexHolomorphicRings (P n)).obj x

local notation "R[" n ", " x "]" => projectiveStalkRing n x

set_option backward.isDefEq.respectTransparency false in
/-- The projective analytic twisting line has a rank-one stalk at every point. -/
theorem nonempty_complexProjectiveAnalyticTwistStalkEquiv (n : ℕ) (d : ℤ)
    (x : complexPoints (P n)) :
    Nonempty
      (((St[n, x]).obj (complexProjectiveAnalyticTwistLine n d) : Type) ≃ₗ[R[n, x]]
        (R[n, x] : Type)) := by
  let Z := complexRingedSpace (P n)
  let L : SheafOfModules (structureSheafRing Z) := complexProjectiveAnalyticTwistLine n d
  let : ∀ x : Z.carrier, IsLocalRing (ringStalk Z x) :=
    complexHolomorphicStalk_isLocalRing (Y := P n)
  let : Stacks.SheafOfModules.IsInvertible Z.presheaf (structureSheafRing Z).property L :=
    (Stacks.SheafOfModules.isInvertible_iff_exists_tensor_iso_unit L).mpr
      ⟨complexProjectiveAnalyticTwistLine n (-d),
        ⟨complexProjectiveAnalyticTwistLineAddIso n d (-d) ≪≫
          (eqToIso (congrArg (complexProjectiveAnalyticTwistLine n) (add_neg_cancel d))) ≪≫
          complexProjectiveAnalyticTwistLineZeroIso n⟩⟩
  obtain ⟨e⟩ := Stacks.SheafOfModules.nonempty_grpStalk_linearEquiv Z L x
  let A := TopCat.Presheaf.stalk (Stacks.SheafOfModules.TensorStalkRingedSpace.O Z) x
  let e' : ((St[n, x]).obj L : Type) ≃ₛₗ[toCommStalkRing Z x] (ringStalk Z x : Type) :=
    (stalkSemilinearId Z x L.val).symm.trans e
  let ρ : (ringStalk Z x : Type) ≃ₛₗ[ofCommStalkRing Z x] (A : Type) :=
    (SemilinearStalk.commStalkRingEquiv Z.presheaf x).symm.toSemilinearEquiv
  let : RingHomCompTriple (toCommStalkRing Z x) (ofCommStalkRing Z x)
      (RingHom.id (A : Type)) :=
    inferInstanceAs (RingHomCompTriple (toCommStalkRing Z x) (ofCommStalkRing Z x) (RingHom.id _))
  let e'' : ((St[n, x]).obj L : Type) ≃ₗ[A] (A : Type) := e'.trans ρ
  exact ⟨e''⟩

/-- Multiplication by the equation of a hyperplane gives the transition to the next twist. -/
abbrev complexProjectiveHyperplaneMultiplication {n : ℕ} (c : Fin (n + 2) → ℂ)
    (F : SheafOfModules.{0} (𝒪[n + 1])) :
    F ⟶ (complexProjectiveAnalyticTwist (n + 1) 1).obj F :=
  sheafSectionMultiplication (complexRingedSpace (P (n + 1))) (complexProjectiveHyperplaneSection c) F

/-- Both the kernel and cokernel of multiplication by the hyperplane equation are direct
images of holomorphic modules on the hyperplane, assuming the vanishing-germ comparison. -/
def ProjectiveHyperplaneAnalyticKernelCokernelStatement : Prop :=
  ClosedImmersionVanishingGermsStatement →
  ∀ (n : ℕ) (c : Fin (n + 2) → ℂ) (k : Fin (n + 2)), c k ≠ 0 →
  ∀ F : SheafOfModules.{0} (𝒪[n + 1]),
    let D := complexModulePushforward (complexProjectiveHyperplane c k)
    let f := complexProjectiveHyperplaneMultiplication c F
    D.essImage (kernel f) ∧ D.essImage (cokernel f)

theorem projectiveHyperplaneAnalyticKernelCokernel :
    ProjectiveHyperplaneAnalyticKernelCokernelStatement := by
  intro h n c k hk F
  exact complexAnalyticSectionSupport (complexProjectiveHyperplane c k)
    (complexProjectiveHyperplaneSection c)
    (fun x => (nonempty_complexProjectiveAnalyticTwistStalkEquiv (n + 1) 1 x).some)
    (projectiveHyperplaneAnalyticSectionCokernel h n c k hk) F

set_option maxHeartbeats 600000 in
set_option backward.isDefEq.respectTransparency false in
/-- Every germ in the kernel of the quotient map is a multiple of the scalar of the
hyperplane equation in the chosen frame. -/
theorem exists_smul_of_stalkMap_hyperplaneCokernel_π_eq_zero {n : ℕ} (c : Fin (n + 2) → ℂ)
    (F : SheafOfModules.{0} (𝒪[n + 1])) (x : complexPoints (P (n + 1)))
    (e : ((St[n + 1, x]).obj (complexProjectiveAnalyticTwistLine (n + 1) 1) : Type)
      ≃ₗ[R[n + 1, x]] (R[n + 1, x] : Type))
    (v : (St[n + 1, x]).obj ((complexProjectiveAnalyticTwist (n + 1) 1).obj F))
    (hv : (St[n + 1, x]).map (cokernel.π (complexProjectiveHyperplaneMultiplication c F)) v = 0) :
    ∃ w : (St[n + 1, x]).obj ((complexProjectiveAnalyticTwist (n + 1) 1).obj F),
      (sheafSectionStalkScalar (complexRingedSpace (P (n + 1))) x
        (complexProjectiveHyperplaneSection c) e : R[n + 1, x]) • w = v := by
  let Z := complexRingedSpace (P (n + 1))
  let L := complexProjectiveAnalyticTwistLine (n + 1) 1
  let s := complexProjectiveHyperplaneSection c
  let T := St[n + 1, x]
  let f := complexProjectiveHyperplaneMultiplication c F
  let S := ShortComplex.mk f (cokernel.π f) (cokernel.condition f)
  have hS : (S.map T).Exact :=
    (exact_iff_stalkFunctor_map_exact S).mp (ShortComplex.exact_cokernel f) x
  obtain ⟨u, hu⟩ := (S.map T).moduleCat_exact_iff.mp hS v hv
  obtain ⟨e₀, e₁, he⟩ := sheafSectionMultiplicationStalk Z x L F s e
  let a : R[n + 1, x] := sheafSectionStalkScalar Z x s e
  refine ⟨e₁.inv.hom (e₀.hom.hom u), ?_⟩
  apply (ModuleCat.mono_iff_injective e₁.hom).mp inferInstance
  change e₁.hom.hom (a • e₁.inv.hom (e₀.hom.hom u)) = e₁.hom.hom v
  have h := he u
  change e₁.hom.hom ((T.map f).hom u) = a • e₀.hom.hom u at h
  change (T.map f).hom u = v at hu
  rw [map_smul, ← hu, h]
  congr 1
  exact CategoryTheory.congr_fun e₁.inv_hom_id (e₀.hom.hom u)

end Langlands.Cohomology.ArtinComparison
