import Langlands.Endoscopy.Weighted.DiagonalFields
import Langlands.Endoscopy.Weighted.DiagonalSplittingField
import Langlands.Endoscopy.Weighted.DiagonalLiftDescent

/-! # Finite Galois realization of the diagonal lift -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.RootInduction.DiagonalModel
open Nonstandard
open scoped ValuativeRel

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2100000
set_option synthInstance.maxHeartbeats 180000
set_option maxRecDepth 14000

universe u
variable {D : BasedDatum} {Γ : Type*} [Group Γ] [Finite Γ] {ρ σ : Γ →* D.datum.Aut}
    {S M : Set D.I} {R : RootInduction ρ σ S M}
    {Q : Type u} [Field Q] [ValuativeRel Q] [TopologicalSpace Q] [IsNonarchimedeanLocalField Q]
    {π : UnramifiedQuotient Q Γ} {n : ℕ} [NeZero n] (B : R.DiagonalModel π n)

section Fields
variable (F E : Type u) [Field F] [Field E]
    [Algebra (B.twist.P.deckFixed true) F] [IsFractionRing (B.twist.P.deckFixed true) F]
    [Algebra (B.twist.P.rationalPatch true) E] [IsFractionRing (B.twist.P.rationalPatch true) E]
    [Algebra F E] [IsScalarTower (B.twist.P.deckFixed true) F E] [Algebra B.k F]

/-- A generic lift over a finite Galois extension, with faithful lattice
 action on the subgroup fixing the cover field. -/
structure FiniteLift (x : Fin (Module.finrank ℤ D.X) → B.twist.P.Pair) where
  T : Type u
  [field : Field T]
  [base : Algebra F T]
  [cover : Algebra E T]
  [tower : IsScalarTower F E T]
  [galois : IsGalois F T]
  [finite : FiniteDimensional F T]
  [constants : Algebra B.k T]
  [baseConstants : IsScalarTower B.k F T]
  [chart : Algebra (B.twist.P.rationalPatch true) T]
  [chartTower : IsScalarTower (B.twist.P.rationalPatch true) E T]
  [chartConstants : IsScalarTower B.k (B.twist.P.rationalPatch true) T]
  lift : B.GenericLift F E T x
  faithful (τ : Gal(T/F)) (ht : lift.descent.action τ = 1)
    (he : ∀ y : E, τ (algebraMap E T y) = algebraMap E T y) : τ = 1

namespace FiniteLift
attribute [instance] field base cover tower galois finite constants baseConstants chart
  chartTower chartConstants
end FiniteLift

variable {B F E} {L : Type u} [Field L] [Algebra F L] [Algebra E L] [IsScalarTower F E L]
    [IsGalois F L] [Algebra B.k L] [IsScalarTower B.k F L]
    [Algebra (B.twist.P.rationalPatch true) L] [IsScalarTower (B.twist.P.rationalPatch true) E L]
    [IsScalarTower B.k (B.twist.P.rationalPatch true) L]
    {x : Fin (Module.finrank ℤ D.X) → B.twist.P.Pair} (G : B.GenericLift F E L x)

private def GenericLift.ofIntermediate (T : IntermediateField F L) [IsGalois F T]
    [FiniteDimensional F T] (i : E →ₐ[F] T) (hi : ∀ y, algebraMap T L (i y) = algebraMap E L y)
    (Y : ToralPoint D T) (hY : ∀ χ, algebraMap T L (Y χ) = G.vector χ)
    (a : Gal(T/F) →* (D.X ≃ₗ[ℤ] D.X)) (ha : ∀ τ : Gal(L/F), a (τ.restrictNormal T) = G.descent.action τ)
    (hk : G.descent.action.ker ⊓ (B.twist.P.deckProj true F E L).ker ≤ T.fixingSubgroup) :
    B.FiniteLift F E x := by
  let P := B.twist.P.rationalPatch true
  letI := i.toRingHom.toAlgebra
  have : IsScalarTower F E T := IsScalarTower.of_algebraMap_eq fun x => (i.commutes x).symm
  have : IsScalarTower E T L := IsScalarTower.of_algebraMap_eq fun y => (hi y).symm
  letI := ((algebraMap E T).comp (algebraMap P E)).toAlgebra
  have : IsScalarTower P E T := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower P T L := IsScalarTower.of_algebraMap_eq fun x => by
    rw [IsScalarTower.algebraMap_apply P E L, IsScalarTower.algebraMap_apply P E T,
      IsScalarTower.algebraMap_apply E T L]
  letI := ((algebraMap F T).comp (algebraMap B.k F)).toAlgebra
  have : IsScalarTower B.k F T := IsScalarTower.of_algebraMap_eq' rfl
  have : IsScalarTower B.k T L := IsScalarTower.of_algebraMap_eq fun c => by
    rw [IsScalarTower.algebraMap_apply B.k F L, IsScalarTower.algebraMap_apply B.k F T,
      IsScalarTower.algebraMap_apply F T L]
  have : IsScalarTower B.k P T := IsScalarTower.of_algebraMap_eq fun c => by
    apply (algebraMap T L).injective
    rw [← IsScalarTower.algebraMap_apply B.k T L, ← IsScalarTower.algebraMap_apply P T L,
      IsScalarTower.algebraMap_apply B.k P L]
  refine { T := T, lift := G.descend Y a hY ha, faithful := ?_ }
  intro τ ht he
  obtain ⟨γ, rfl⟩ := AlgEquiv.restrictNormalHom_surjective L τ
  have hg : γ ∈ G.descent.action.ker := by
    rw [MonoidHom.mem_ker, ← ha]
    exact ht
  have hd : γ ∈ (B.twist.P.deckProj true F E L).ker := by
    apply (B.twist.P.mem_ker_deckProj true F E L γ).mpr
    intro y
    rw [IsScalarTower.algebraMap_apply E T L, ← AlgEquiv.restrictNormal_commutes]
    exact congrArg (algebraMap T L) (he y)
  apply MonoidHom.mem_ker.mp
  rw [IntermediateField.restrictNormalHom_ker]
  exact hk ⟨hg, hd⟩

/-- Descend to the fixed field of the joint kernel. -/
def GenericLift.finiteLift (hW : IsUnit (Nat.card D.datum.weylGroup : B.k)) :
    B.FiniteLift F E x := by
  have := G.splittingField_finite hW
  exact G.ofIntermediate G.splittingField G.splitCover (fun _ => rfl)
    G.splitVector G.splitVector_apply (G.splitAction hW) (G.splitAction_restrict hW)
    (G.fixingSubgroup_splittingField hW).ge

end Fields

theorem finiteLift_nonempty (A : B.twist.P.FunctionFields true)
    (hW : IsUnit (Nat.card D.datum.weylGroup : B.k))
    {Z : ToralPoint D (SeparableClosure Q)} {N m : ℕ} (J : B.Jet Z N)
    {x : Fin (Module.finrank ℤ D.X) → B.twist.P.Pair} (hx : J.Sections m x) :
    Nonempty (B.FiniteLift A.F A.E x) := by
  obtain ⟨G⟩ := B.lift_over_functionFields A hW J hx
  exact ⟨G.finiteLift hW⟩

end Langlands.Endoscopy.Weighted.RootInduction.DiagonalModel
