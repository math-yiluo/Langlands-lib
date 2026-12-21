import Langlands.Endoscopy.Weighted.DiagramUnramifiedSplitting
import Langlands.Endoscopy.Weighted.DiagramShiftStability
import Langlands.Endoscopy.Weighted.DiagramAmbientRegular
import Langlands.Endoscopy.Weighted.LocalExponential.TorusValues

/-! # The shifted stable Lie parameter in an unramified diagram -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel TensorProduct

namespace Langlands.Endoscopy.Weighted

open GroupScheme GaloisPointComparison DiagramReferenceCoordinates DiagramUnramifiedCharts
open scoped GeometricLie

universe v

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {ε : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  {Q : DiagramUnramified O ε}
  {m a h b g p n : DiagramPinned F (SeparableClosure F)} {L : DiagramLieData m a h b g}
  {C : DiagramReferenceCoordinates D L.D m.datum}
  {P : C.Comparison Q} {U : DiagramUnramifiedCharts Q L C}
  {I : DiagramInnerData L p} {S : DiagramShiftData I n}

local notation "Ω" => SeparableClosure F
local notation "𝔹" => GroupScheme.baseChange (algebraBaseMap F Ω)
local notation "𝕋" => CommGroupScheme.baseChange (algebraBaseMap F Ω)

/-- The two rational centralizers with their prescribed geometric torus
identifications, up to conjugation in the respective centralizers. -/
structure DiagramUnramifiedAlignment (U : DiagramUnramifiedCharts Q L C)
    (S : DiagramShiftData I n) where
  twist : C.θ = L.T.θ
  projection : C.projection = L.T.π
  left : m.group ≅ Q.pair.E
  right : n.group ≅ Q.point.twist.D
  first : IsDiagramTorusTransport m m U.source left.hom (LinearEquiv.refl ℤ m.datum.Y) ⊤ 1
  second : IsDiagramTorusTransport g n U.target right.hom S.inner ⊤ 1

namespace DiagramUnramifiedAlignment

attribute [local instance] affineSource affineTarget affineFixed affineEndo affineGroup

variable (A : DiagramUnramifiedAlignment U S) (R : Differential P)

/-- The original group embedding of the rational twisted centralizer. -/
def inclusion : n.group ⟶ D.G := A.right.hom ≫ Q.point.twist.i

/-- Character values of a geometric point of the endoscopic torus. -/
def values (t : GeometricLie.Points Ω Q.pair.B.toGrp) : m.datum.X →+ Additive Ωˣ :=
  (LocalExp.pointValue (T := (𝕋).obj Q.pair.B)
    (rationalCoeffEquiv Ω (baseChanged F Ω Q.pair.B.toGrp)
      ((baseChangeCoeffEquiv F Ω Q.pair.B.toGrp).symm t))).comp R.endoChar.toAddMonoidHom

/-- A source vector can be put into the diagram torus by geometric conjugation. -/
def Represents (Y : m.lie) (x : Ω ⊗[ℤ] a.datum.Y) (y : DiagramCenter Ω m.datum) : Prop :=
  ∃ r : GeometricLie.Points Ω Q.pair.E,
    r • lieKernelMapLinear Q.pair.E (Algebra.ofId F Ω) (Lie.targetMapLinear A.left.hom F Y) =
      sourceVector (L := L) R x y

/-- The regular group element in the same geometric torus, with
the exponential identity on all characters. -/
def RegularProduct (x : Ω ⊗[ℤ] a.datum.Y) (y : DiagramCenter Ω m.datum)
    (gammaB : GeometricLie.Points Ω Q.pair.B.toGrp) : Prop :=
  let e := values (L := L) R Q.pair.e
  let c := values (L := L) R gammaB
  HasDiagramCentralizerRoots L.C e ∧ DiagramGroupRegular L.C c ∧
    ∃ exp : Ω → Ω, exp 0 = 1 ∧
      ∀ χ, ((c χ).toMul : Ω) = ((e χ).toMul : Ω) * exp (L.sourcePoint x y χ)

/-- The rational parameter and the geometric orbit used at all twists. -/
def Descent (Y : m.lie) (x : Ω ⊗[ℤ] a.datum.Y) (y : DiagramCenter Ω m.datum)
    (q : Set h.lie × g.lie) : Prop :=
  let Z₀ := targetVector (L := L) R x y
  let N := Q.point.twist.N
  let i := U.target ≫ (𝔹).map Q.point.twist.i
  q.1.Nonempty ∧
  (∀ σ : Ω ≃ₐ[F] Ω, ∃ r ∈ N, σ • Z₀ = r • Z₀) ∧
  (∃! Z', S.Transports q.2 Z') ∧
  ∀ Z', S.Transports q.2 Z' →
    S.geometricOrbit A.inclusion q.1 Z' = {V | ∃ r ∈ N, r • Z₀ = V} ∧
    ∀ s z, IsDiagramSplitting Ω L.C s z →
      let t := diagramSecondCoordinates Ω L.C (s x, z y)
      ToralRegular (diagramToralPoint g.datum Ω t) ∧
      Z₀ ∈ diagramTorusImages g i (diagramToralPoint g.datum Ω t) ∧
      Set.BijOn (S.shift Z') (I.classOf q.1)
        (stableToralClass n.pin (S.point (s x) (z y).1 (z y).2)) ∧
      ∀ ψ, IsDiagramIsogeny L.P ψ → L.Realizes ψ Y q x y (s x) (z y).1 (z y).2

end DiagramUnramifiedAlignment

open DiagramUnramifiedAlignment

/-- The toral inverse for a regular product determines the rational
barred class and central parameter, and realizes the shifted orbit
in the original Lie algebra, with no rational torus condition on `Y`. -/
def DiagramUnramifiedParameterStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
    {Z : DiagramCentralCocycle D} {X : Type v}
    {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
    {O : DiagramOrigin Z B} {ε : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
    {Q : DiagramUnramified O ε} {m a h b g p n : DiagramPinned F (SeparableClosure F)}
    {L : DiagramLieData m a h b g} {C : DiagramReferenceCoordinates D L.D m.datum}
    {P : C.Comparison Q} {U : DiagramUnramifiedCharts Q L C}
    {I : DiagramInnerData L p} {S : DiagramShiftData I n}
    (A : DiagramUnramifiedAlignment U S) (R : Differential P),
    let f := A.inclusion
    let N := Q.point.twist.N
    let i := U.target ≫ (GroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))).map
      Q.point.twist.i
    IsQuasiSplit b.group →
    IsClosedSubgroup f ∧
    (n.group.affinePointsTarget f (CommAlgCat.of F (SeparableClosure F))).range = N ∧
    IsMaximalTorus U.target ∧ IsDiagramTorusTransport g n i f S.inner N 1 ∧
    (∃ ψ, IsDiagramIsogeny L.P ψ) ∧ (∃ s z, IsDiagramSplitting (SeparableClosure F) L.C s z) ∧
    ∀ Y x y, (A.Represents R Y x y ↔ Y ∈ stableToralClass m.pin (L.sourcePoint x y)) ∧
      (A.Represents R Y x y → ∀ gammaB, RegularProduct (L := L) R x y gammaB →
        ToralRegular (L.sourcePoint x y) ∧ (∃! q, L.IsParameter Y q) ∧
        ∀ q, L.IsParameter Y q → A.Descent R Y x y q)


end Langlands.Endoscopy.Weighted
