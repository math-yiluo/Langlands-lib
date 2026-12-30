import Langlands.Endoscopy.MW.RationalDiagram

/-! # Descent of the two maximal tori and the diagram morphism -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open GaloisPointComparison SimultaneousTransfer CentralFibre
universe u
attribute [local instance] SplitPinning.towerAffine

namespace SpaceNorm
variable {F : Type u} [Field F] {G H : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {α : G ≅ G} {β : baseChanged F (AlgebraicClosure F) H ≅ baseChanged F (AlgebraicClosure F) H}
  (N : NormChart ((baseChange (toAlgebraicClosure F)).mapIso α) β)
local notation "Ω" => AlgebraicClosure F
local notation "bc" => GroupScheme.baseChange (baseMap F Ω)

/-- A rational realization of a transported norm map. Both inclusions and
    the quotient map are recovered as morphisms over the algebraic closure. -/
structure DiagramTori (x : SpaceGroup Ω G) (y : SpaceGroup Ω H) where
  T : CommGroupScheme (Spec (CommRingCat.of F))
  U : CommGroupScheme (Spec (CommRingCat.of F))
  i : T.toGrp ⟶ G
  j : U.toGrp ⟶ H
  maximal : IsMaximalTorus i
  maximal' : IsMaximalTorus j
  f : T.toGrp ⟶ U.toGrp
  c : (bc).obj T.toGrp ≅ N.P.torus.toGrp
  d : (bc).obj U.toGrp ≅ N.Q.torus.toGrp
  source : (bc).map i = c.hom ≫ N.P.inclusion ≫ (((bc).obj G).innerIso x⁻¹).hom
  target : (bc).map j = d.hom ≫ N.Q.inclusion ≫ (((bc).obj H).innerIso y⁻¹).hom
  quotient : (bc).map f = c.hom ≫ CommGroupScheme.groupHom N.ξ ≫ d.inv

end SpaceNorm
open SpaceNorm

/-- A Galois-stable transported graph gives rational maximal tori with
    the prescribed morphism, also for a singular diagram. -/
def DiagramToriStatement : Prop :=
  ∀ {F : Type u} [Field F] [CharZero F] {G H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    {α : G ≅ G} {β : baseChanged F (AlgebraicClosure F) H ≅ baseChanged F (AlgebraicClosure F) H}
    (N : NormChart ((baseChange (toAlgebraicClosure F)).mapIso α) β)
    (x : SpaceGroup (AlgebraicClosure F) G) (y : SpaceGroup (AlgebraicClosure F) H),
    GraphDescends N x y → Nonempty (DiagramTori N x y)

end Langlands.Endoscopy.MW
