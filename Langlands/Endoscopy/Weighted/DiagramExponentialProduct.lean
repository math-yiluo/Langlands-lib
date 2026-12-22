import Langlands.Endoscopy.Weighted.DiagramCompactTorus
import Langlands.Endoscopy.Weighted.DiagramIsogenyExp
import Langlands.Endoscopy.Weighted.DiagramUnramifiedParameter
import Langlands.Endoscopy.Weighted.DiagramGeometricClass

/-! # The two exponential products in a compact diagram -/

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
local notation "𝔸" => CommAlgCat.of F Ω

open DiagramUnramifiedAlignment
attribute [local instance] affineSource affineTarget affineFixed affineEndo affineGroup

/-- Simultaneous coordinates for the rational logarithm, the endoscopic
product and the exponential lift in the original group. -/
structure DiagramExponentialProduct (A : DiagramUnramifiedAlignment U S) (R : Differential P)
    (gamma u₀ : D.H.affinePoints 𝔸) where
  Y : m.lie
  u : rationalPoints m.group
  nilpotent : IsTopNilpotent m.group Y
  logarithm : IsLieExponential m.group Y u
  displacement : twistRationalMap F D.H (rationalPoints.map (A.left.hom ≫ Q.pair.k) u) = u₀
  x : Ω ⊗[ℤ] a.datum.Y
  y : DiagramCenter Ω m.datum
  r : Q.pair.E.affinePoints 𝔸
  represents : r • lieKernelMapLinear Q.pair.E (Algebra.ofId F Ω)
      (Lie.targetMapLinear A.left.hom F Y) = sourceVector (L := L) R x y
  a₀ : affinePoints Q.torus.W.toGrp 𝔸
  c : affinePoints Q.pair.B.toGrp 𝔸
  projection : affinePointsTarget Q.torus.W.toGrp (Q.torus.w ≫ Q.pair.π) 𝔸 a₀ * Q.pair.e = c
  product : gamma = MulAut.conj (Q.pair.E.affinePointsTarget Q.pair.k 𝔸 r)⁻¹
    (affinePointsTarget Q.pair.B.toGrp (Q.pair.b ≫ Q.pair.k) 𝔸 c)
  characters : ∃ f : Ω → Ω, f 0 = 1 ∧ ∀ χ,
    ((values (L := L) R c χ).toMul : Ω) = ((values (L := L) R Q.pair.e χ).toMul : Ω) *
      f (L.sourcePoint x y χ)
  exponential : DiagramExpPair D.G (targetVector (L := L) R x y)
    (affinePointsTarget Q.torus.W.toGrp (Q.torus.w ≫ Q.pair.s) 𝔸 a₀)
  centralizer : affinePointsTarget Q.torus.W.toGrp (Q.torus.w ≫ Q.pair.s) 𝔸 a₀ ∈ Q.point.twist.N
  matching : O.GeometricPair gamma (B.left
    (affinePointsTarget Q.torus.W.toGrp (Q.torus.w ≫ Q.pair.s) 𝔸 a₀) Q.point.twist.base)

/-- A compact torus with its exponential bound suffices to transfer
the unipotent factor through the inverse differential. -/
def DiagramExponentialProductStatement : Prop :=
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
    ∀ [MulAction (SeparableClosure F ≃ₐ[F] SeparableClosure F) X]
      (gamma u₀ : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))),
      gamma = u₀ * ε → DiagramCompactTorus Q gamma u₀ →
      Nonempty (DiagramExponentialProduct A R gamma u₀)


end Langlands.Endoscopy.Weighted
