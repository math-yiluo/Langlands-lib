import Langlands.Endoscopy.LocalDuality.TorusRestriction

/-! # Algebraic fundamental group projection in a geometric torus chart -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme AlgebraicFundamentalGroup LocalDuality
universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- A projection computed by any geometric conjugator carrying the given
inclusion to the chosen presentation of the algebraic fundamental group. -/
def IsGeometricProjection {F K : Type u} [Field F] [Field K] [Algebra F K]
    [IsSepClosure F K] {G : GroupScheme (Spec (CommRingCat.of F))}
    (hG : IsConnectedReductive G) {T : CommGroupScheme (Spec (CommRingCat.of K))}
    (j : T.toGrp ⟶ (GroupScheme.baseChange (algebraBaseMap F K)).obj G)
    (π : cocharacterLattice T →ₗ[ℤ] fundamentalGroup F G K hG) : Prop :=
  let B := GroupScheme.baseChange (algebraBaseMap F K)
  let c := chosenChoice F G hG
  ∀ (g : rationalPoints (B.obj G))
    (e : T ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj c.torus),
    j ≫ ((B.obj G).innerIso g).hom = CommGroupScheme.groupHom e.hom ≫ B.map c.inclusion →
      ∀ y, π y = c.projection K (y ≫ e.hom)

/-- The canonical projection from any geometric maximal split torus exists,
is unique and surjective, and computes maps from tori factoring through it
after geometric conjugation. -/
def GeometricProjectionStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
    (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G)
    (T : CommGroupScheme (Spec (CommRingCat.of K)))
    (j : T.toGrp ⟶ (GroupScheme.baseChange (algebraBaseMap F K)).obj G),
    IsMaximalSplitTorus (T := T) j →
    (∃! π, IsGeometricProjection hG j π) ∧
    ∀ π, IsGeometricProjection hG j π → Function.Surjective π ∧
      ∀ (I : CommGroupScheme (Spec (CommRingCat.of F))) (hI : IsTorus I.toGrp)
        (f : I.toGrp ⟶ G),
        let B := GroupScheme.baseChange (algebraBaseMap F K)
        ∀ (x : rationalPoints (B.obj G))
          (d : (CommGroupScheme.baseChange (algebraBaseMap F K)).obj I ⟶ T),
          B.map f ≫ ((B.obj G).innerIso x).hom = CommGroupScheme.groupHom d ≫ j →
          ∀ y, torusFundamentalMap F K I hI G hG f y = π (y ≫ d)

end Langlands.Endoscopy.TwistedTransferFactor
