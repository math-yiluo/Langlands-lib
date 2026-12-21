import Langlands.Endoscopy.Weighted.DiagramUnramified
import Langlands.Endoscopy.Weighted.DiagramFixedIsogeny
import Langlands.Endoscopy.Weighted.DiagramTorus
import Langlands.GroupScheme.Torus.ConnectedReductive

/-! # Cocharacter maps of the unramified diagram -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel TensorProduct

namespace Langlands.Endoscopy.Weighted

open GroupScheme CharZeroLocalField Nonstandard

universe v

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {ε : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}

local notation "𝔹" => GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))
local notation "𝕋" => CommGroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))

/-- Cocharacter coordinates of the reference tori. The automorphism of
the based datum acts on cocharacters by the inverse transpose. -/
structure DiagramReferenceCoordinates (D : DiagramReference F) (A A' : BasedDatum.{0,0,0}) where
  source : A.Y ≃ₗ[ℤ] cocharacterLattice ((𝕋).obj D.T)
  target : A'.Y ≃ₗ[ℤ] cocharacterLattice ((𝕋).obj D.U)
  θ : A.datum.Aut
  action : ∀ x, source (diagramTwist (D := A) θ x) =
    diagramPush ((𝔹).map D.α.asIso.hom) (source x)

namespace DiagramReferenceCoordinates

variable {A A' : BasedDatum.{0,0,0}} (C : DiagramReferenceCoordinates D A A')
  (Q : DiagramUnramified O ε)

/-- The projection in the reference coordinates. -/
def projection : A.Y →+ A'.Y :=
  (C.target.symm.toLinearMap.comp ((diagramPush D.ξ).comp C.source.toLinearMap)).toAddMonoidHom

/-- The inclusion of the neutral fixed torus followed by conjugation by `g₀`. -/
def fixed : cocharacterLattice ((𝕋).obj Q.torus.W) →ₗ[ℤ] A.Y :=
  C.source.symm.toLinearMap.comp
    (diagramPush ((𝔹).map Q.torus.w ≫ CommGroupScheme.groupHom Q.pair.c.hom))

/-- Conjugation by `h` on the endoscopic torus. -/
def endoscopic : cocharacterLattice ((𝕋).obj Q.pair.B) →ₗ[ℤ] A'.Y :=
  C.target.symm.toLinearMap.comp (diagramPush (CommGroupScheme.groupHom Q.pair.d.hom))

local instance affineSource : IsAffineHom Q.pair.S.toGrp.X.hom :=
  Q.pair.maxS.1.isConnectedReductive_of_fieldSplitting.isAffineHom

local instance affineTarget : IsAffineHom Q.pair.B.toGrp.X.hom :=
  Q.pair.maxB.1.isConnectedReductive_of_fieldSplitting.isAffineHom

local instance affineFixed : IsAffineHom Q.torus.W.toGrp.X.hom :=
  Q.torus.maximal.1.isConnectedReductive_of_fieldSplitting.isAffineHom

/-- The geometric maps realize the lattice quotient and the fixed lattice.
The integral norm inverse induces the inverse in reference coordinates
after division by a prime-to-residue-characteristic period. -/
structure Comparison where
  injective : Function.Injective (C.fixed Q)
  image : ∀ x, x ∈ LinearMap.range (C.fixed Q) ↔ diagramTwist (D := A) C.θ x = x
  bijective : Function.Bijective (C.endoscopic Q)
  square : ∀ x, C.projection (C.fixed Q x) =
    C.endoscopic Q (diagramPush ((𝔹).map (Q.torus.w ≫ Q.pair.π)) x)
  n : ℕ
  tame : (residueChar F).Coprime n
  period : Q.pair.β ^ n = 1
  quotient : DiagramTorusQuotient A A' C.θ n C.projection
  R : DiagramNormInverse Q.pair.β n Q.torus.w Q.pair.π
  normalized : ∀ (k : Type) [Field k] [CharZero k],
    ∃ j, IsDiagramInverse (D := A) (D' := A') k C.θ C.projection j ∧
      ∀ y, (n : k) • j ((1 : k) ⊗ₜ[ℤ] C.endoscopic Q y) =
        (1 : k) ⊗ₜ[ℤ] C.fixed Q (diagramPush ((𝔹).map R.r) y)

end DiagramReferenceCoordinates

/-- Every unramified diagram gives the comparison in any compatible
reference coordinates. -/
def DiagramUnramifiedCoordinatesStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
    {Z : DiagramCentralCocycle D} {X : Type v}
    {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
    {O : DiagramOrigin Z B} {ε : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
    (Q : DiagramUnramified O ε) {A A' : BasedDatum.{0,0,0}} (C : DiagramReferenceCoordinates D A A'),
    Nonempty (C.Comparison Q)

end Langlands.Endoscopy.Weighted
