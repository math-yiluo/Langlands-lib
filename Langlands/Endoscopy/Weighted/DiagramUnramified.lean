import Langlands.Endoscopy.Weighted.DiagramFixedSubtorus
import Langlands.Endoscopy.Weighted.DiagramTwistedPoint

/-! # Unramified diagrams with identity final conjugator -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme CharZeroLocalField

universe u v

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}

local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)
local notation "𝔹" => GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))

/-- A diagram with `T = T₀`, `g₁ = 1` and compatible hyperspecial intersections.
The last field puts the fixed torus in the connected centralizer of the
very same twisted point obtained from the quotient lift. -/
structure DiagramUnramified {Z : DiagramCentralCocycle D} {X : Type v}
    {B : TwistedSpace (D.G.affinePoints 𝔸) X} (O : DiagramOrigin Z B) (ε : D.H.affinePoints 𝔸) where
  pair : DiagramIntegralPair D ε
  intertwine : (𝔹).map pair.β.asIso.hom ≫ CommGroupScheme.groupHom pair.c.hom =
    CommGroupScheme.groupHom pair.c.hom ≫ (𝔹).map D.α.asIso.hom
  coordinate : DiagramTorsionPoint Z pair
  point : DiagramTwistedPoint O coordinate
  torus : DiagramFixedSubtorus point.twist.i pair.s pair.β D.M point.model pair.MS

/-- The unramified diagram for an integral prime-to-`p` endoscopic
coordinate satisfying the twisted Galois equation. -/
def DiagramUnramifiedStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F},
    letI : IsAffineHom D.G.X.hom := D.redG.isAffineHom
    WaldspurgerGroupBound F D.G → HasFixedRegularDirection D.t D.α →
    let K := CommAlgCat.of F (SeparableClosure F)
    ∀ {Z : DiagramCentralCocycle D} {X : Type v} {B : TwistedSpace (D.G.affinePoints K) X}
      (O : DiagramOrigin Z B) (ε : D.H.affinePoints K),
      ε ∈ unramifiedUnit D.N → DiagramTorsion (residueChar F) ε → Z.RationalH ε →
      Nonempty (DiagramUnramified O ε)

end Langlands.Endoscopy.Weighted
