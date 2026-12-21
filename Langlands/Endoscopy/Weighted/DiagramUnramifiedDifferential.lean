import Langlands.Endoscopy.Weighted.DiagramUnramifiedCoordinates
import Langlands.Endoscopy.Weighted.DiagramCartan
import Langlands.Endoscopy.Weighted.TorusExponential

/-! # The unramified diagram on geometric torus Lie algebras -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel TensorProduct

namespace Langlands.Endoscopy.Weighted

open GroupScheme Nonstandard

universe v

/-- The geometric version of `torusDifferential`, permitting a tangent
vector defined over the splitting field. -/
def diagramGeometricDifferential {F : Type} [Field F] (K : Type) [Field K] [Algebra F K]
    (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (χ : characterLattice ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T))
    (Y : Additive (lieKernel T.toGrp K)) : K :=
  (Lie.characterValue χ ((Lie.kernelBaseChangeEquiv F K T.toGrp K).symm Y.toMul).val).val.snd

namespace DiagramReferenceCoordinates

attribute [local instance] affineSource affineTarget affineFixed

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {ε : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  {A A' : BasedDatum.{0,0,0}} {C : DiagramReferenceCoordinates D A A'}
  {Q : DiagramUnramified O ε}

local notation "Ω" => SeparableClosure F
local notation "𝕋" => CommGroupScheme.baseChange (algebraBaseMap F Ω)

/-- The inverse differential in geometric coordinates. Its source
is the quotient torus and its target is the neutral fixed torus. -/
structure Differential (P : C.Comparison Q) where
  endoChar : A'.X ≃+ characterLattice ((𝕋).obj Q.pair.B)
  fixedChar : A.X →+ characterLattice ((𝕋).obj Q.torus.W)
  pairB : ∀ χ u, latticePairing _ (endoChar χ) u = A'.datum.toLinearMap χ (C.endoscopic Q u)
  pairW : ∀ χ u, latticePairing _ (fixedChar χ) u = A.datum.toLinearMap χ (C.fixed Q u)
  tangent : (Ω ⊗[ℤ] A'.Y) ≃ₗ[Ω] Additive (lieKernel Q.pair.B.toGrp Ω)
  inverse : Additive (lieKernel Q.pair.B.toGrp Ω) ≃ₗ[Ω] Additive (lieKernel Q.torus.W.toGrp Ω)
  forward : inverse.symm.toLinearMap = Lie.targetMapLinear (Q.torus.w ≫ Q.pair.π) Ω
  rational : ∀ Y, inverse (lieKernelMapLinear Q.pair.B.toGrp (Algebra.ofId F Ω) Y) =
    lieKernelMapLinear Q.torus.W.toGrp (Algebra.ofId F Ω) (P.R.j Y)
  evalB : ∀ y χ, diagramGeometricDifferential Ω Q.pair.B (endoChar χ) (tangent y) =
    diagramToralPoint A' Ω y χ
  evalW : ∀ J, IsDiagramInverse (D := A) (D' := A') Ω C.θ C.projection J →
    ∀ y χ, diagramGeometricDifferential Ω Q.torus.W (fixedChar χ) (inverse (tangent y)) =
      diagramToralPoint A Ω (J y) χ

end DiagramReferenceCoordinates

/-- The inverse in cocharacter coordinates gives the geometric
inverse differential and agrees with the rational norm inverse. -/
def DiagramUnramifiedDifferentialStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
    {Z : DiagramCentralCocycle D} {X : Type v}
    {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
    {O : DiagramOrigin Z B} {ε : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
    {Q : DiagramUnramified O ε} {A A' : BasedDatum.{0,0,0}} {C : DiagramReferenceCoordinates D A A'}
    (P : C.Comparison Q), Nonempty (DiagramReferenceCoordinates.Differential P)


end Langlands.Endoscopy.Weighted
