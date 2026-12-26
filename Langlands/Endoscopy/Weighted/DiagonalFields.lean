import Langlands.Endoscopy.Weighted.DiagonalLocalLift

/-! # Compatible fraction fields and a common separable closure -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard
open scoped ValuativeRel

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 150000
set_option maxRecDepth 14000

universe u
namespace DiagonalPencil
variable {k K : Type u} [Field k] [Finite k] [Field K] [Algebra k K] [Finite K]
    {n : ℕ} [NeZero n] (P : DiagonalPencil k K n) (s : Bool)

/-- A choice of function fields of the quotient and cover, together with
an embedding of the cover field in the separable closure of the base. -/
structure FunctionFields where
  F : Type u
  E : Type u
  [base : Field F]
  [cover : Field E]
  [baseMap : Algebra (P.deckFixed s) F]
  [coverMap : Algebra (P.rationalPatch s) E]
  [baseFraction : IsFractionRing (P.deckFixed s) F]
  [coverFraction : IsFractionRing (P.rationalPatch s) E]
  [extension : Algebra F E]
  [extensionTower : IsScalarTower (P.deckFixed s) F E]
  [baseConstants : Algebra k F]
  [baseTower : IsScalarTower k (P.deckFixed s) F]
  [overCover : Algebra E (SeparableClosure F)]
  [coverTower : IsScalarTower F E (SeparableClosure F)]
  [chartMap : Algebra (P.rationalPatch s) (SeparableClosure F)]
  [chartTower : IsScalarTower (P.rationalPatch s) E (SeparableClosure F)]
  [constants : Algebra k (SeparableClosure F)]
  [constantTower : IsScalarTower k F (SeparableClosure F)]
  [constantChart : IsScalarTower k (P.rationalPatch s) (SeparableClosure F)]

namespace FunctionFields
attribute [instance] base cover baseMap coverMap baseFraction coverFraction extension
  extensionTower baseConstants baseTower overCover coverTower chartMap chartTower constants
  constantTower constantChart

variable {P s} (A : P.FunctionFields s)

instance galois : IsGalois A.F A.E := P.deck_isGalois s A.F A.E
instance finite : FiniteDimensional A.F A.E := P.deck_finiteDimensional s A.F A.E
instance galois_cover : IsGalois A.E (SeparableClosure A.F) :=
  IsGalois.tower_top_of_isGalois A.F A.E (SeparableClosure A.F)

end FunctionFields

private def fieldsOfFraction (F E : Type u) [Field F] [Field E]
    [Algebra (P.deckFixed s) F] [IsFractionRing (P.deckFixed s) F]
    [Algebra (P.rationalPatch s) E] [IsFractionRing (P.rationalPatch s) E] :
    P.FunctionFields s := by
  let A := P.deckFixed s
  let B := P.rationalPatch s
  let L := SeparableClosure F
  have hi : Function.Injective (algebraMap A E) :=
    (IsFractionRing.injective B E).comp
      (show Function.Injective (algebraMap A B) from fun _ _ h => Subtype.ext h)
  letI := (IsFractionRing.lift (K := F) hi).toAlgebra
  haveI : IsScalarTower A F E := IsScalarTower.of_algebraMap_eq fun x =>
    (IsFractionRing.lift_algebraMap (K := F) hi x).symm
  haveI : IsGalois F E := P.deck_isGalois s F E
  let i := (IsSepClosed.lift : E →ₐ[F] L)
  letI := i.toRingHom.toAlgebra
  haveI : IsScalarTower F E L := IsScalarTower.of_algebraMap_eq fun c => (i.commutes c).symm
  letI := ((algebraMap E L).comp (algebraMap B E)).toAlgebra
  haveI : IsScalarTower B E L := IsScalarTower.of_algebraMap_eq' rfl
  letI := ((algebraMap A F).comp (algebraMap k A)).toAlgebra
  haveI : IsScalarTower k A F := IsScalarTower.of_algebraMap_eq' rfl
  letI := ((algebraMap F L).comp (algebraMap k F)).toAlgebra
  haveI : IsScalarTower k F L := IsScalarTower.of_algebraMap_eq' rfl
  haveI : IsScalarTower k B L := by
    apply IsScalarTower.of_algebraMap_eq
    intro c
    rw [IsScalarTower.algebraMap_apply k F L, IsScalarTower.algebraMap_apply k A F,
      IsScalarTower.algebraMap_apply F E L, ← IsScalarTower.algebraMap_apply A F E,
      IsScalarTower.algebraMap_apply B E L]
    rfl
  exact { F := F, E := E }

/-- Use the fraction rings and choose a lift of the finite Galois extension. -/
def functionFields : P.FunctionFields s :=
  P.fieldsOfFraction s (FractionRing (P.deckFixed s)) (FractionRing (P.rationalPatch s))

end DiagonalPencil

namespace RootInduction.DiagonalModel
variable {D : BasedDatum} {Γ : Type*} [Group Γ] [Finite Γ] {ρ σ : Γ →* D.datum.Aut}
    {S M : Set D.I} {R : RootInduction ρ σ S M}
    {Q : Type u} [Field Q] [ValuativeRel Q] [TopologicalSpace Q] [IsNonarchimedeanLocalField Q]
    {π : UnramifiedQuotient Q Γ} {n : ℕ} [NeZero n] (B : R.DiagonalModel π n)

theorem lift_over_functionFields (A : B.twist.P.FunctionFields true)
    (hW : IsUnit (Nat.card D.datum.weylGroup : B.k))
    {Z : ToralPoint D (SeparableClosure Q)} {N m : ℕ} (J : B.Jet Z N)
    {x : Fin (Module.finrank ℤ D.X) → B.twist.P.Pair} (hx : J.Sections m x) :
    Nonempty (B.GenericLift A.F A.E (SeparableClosure A.F) x) :=
  B.genericLift_nonempty A.F A.E (SeparableClosure A.F) hW J hx

end RootInduction.DiagonalModel
end Langlands.Endoscopy.Weighted
