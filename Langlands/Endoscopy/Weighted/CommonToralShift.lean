import Langlands.Endoscopy.Weighted.CommonShiftedDiagram
import Langlands.Endoscopy.Weighted.DiagramTransportPlacement
import Langlands.Endoscopy.Weighted.DiagramUnramifiedParameterProof

/-! A single shift for the matching parameter, finite torus and common representatives. -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel TensorProduct

namespace Langlands.Endoscopy.Weighted.Unramified
open Nonstandard CentralProjection RationalLie GroupScheme CharZeroLocalField GaloisPointComparison TwistedConjugacy
open DiagramReferenceCoordinates DiagramUnramifiedCharts DiagramUnramifiedAlignment
open scoped GeometricLie

attribute [local instance] diagramTopology affineGroup affineSource affineTarget affineEndo affineFixed

universe a b d e m v

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {P : InducedRegular.{a,b,d,0,e,0} F}
  {H : Type m} [Group H] [TopologicalSpace H] {R : CompactOrigin P.R H}
  {C : DiagramLevi (D := D) (Z := Z) (B := B) P R O} {M : DiagramLeviModel C}
  {j : P.L.rows.regular}  {ε : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  {Q : DiagramUnramified O ε} {s c h b₀ g p n : DiagramPinned F (SeparableClosure F)}
  {L : DiagramLieData s c h b₀ g} {U : DiagramReferenceCoordinates D L.D s.datum}
  {W : U.Comparison Q} {Y : DiagramUnramifiedCharts Q L U}
  {I : DiagramInnerData L p} {S : DiagramShiftData I n}

local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)

variable {A : DiagramUnramifiedAlignment Y S} {r : Differential W}
  {gamma u₀ : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}

local notation "Ω" => SeparableClosure F
set_option maxHeartbeats 2200000

namespace CommonTwists
variable {B₀ : IntegralMatching C M j A r gamma u₀} (D₀ : CommonTwists B₀)

open scoped GroupScheme.Lie.FieldLie
set_option maxRecDepth 4096
set_option backward.isDefEq.respectTransparency false

variable {N : Type} [NormedField N] [Algebra F N] [CharZero N] [IsUltrametricDist N]
  [CompleteSpace N] [FiniteDimensional F N] [Algebra N (SeparableClosure F)]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} [IsAffineHom T.toGrp.X.hom]
  {R₁ : DiagramRootChart D₀.face.small.lattice N T} (t : DiagramTorusMatch R₁)

/-- The common representative with its barred parameters fixed by the finite torus. -/
structure ToralShift where
  Ybar : h.lie
  source : Ybar ∈ stableToralClass h.pin t.geometricBarred
  barred : B₀.parameter.q.1 = stableToralClass h.pin t.geometricBarred
  central : IsDiagramCentralLie g.pin t.ambientCenter B₀.parameter.q.2
  X₀ : D₀.upper.lie
  origin : X₀ ∈ stableToralClass D₀.upper.pin (D₀.face.small.point t.geometricBarred)
  Z₀ : D₀.lower.lie
  transports : D₀.shift.small.Transports B₀.parameter.q.2 Z₀
  base : D₀.shift.small.shift Z₀ X₀ = D₀.x

/-- Uniqueness of the original parameter allows the shift to use the
    projection of the chosen common representative. -/
theorem exists_toralShift (hb : IsQuasiSplit b₀.group)
    (hY : B₀.parameter.product.Y ∈ stableToralClass s.pin t.geometricSource) :
    Nonempty (D₀.ToralShift t) := by
  obtain ⟨a₀⟩ := t.exists_finiteShift D₀.shift.small _ hb hY
  have he := B₀.parameter.unique _ a₀.parameter
  have hu : B₀.parameter.q.1 = stableToralClass h.pin t.geometricBarred :=
    congrArg Prod.fst he.symm
  have hz : IsDiagramCentralLie g.pin t.ambientCenter B₀.parameter.q.2 := by
    rw [← he]
    exact a₀.central
  obtain ⟨-, Z', ρ, pr, ht, -, -, -, hc, -⟩ := D₀.common
  obtain ⟨hx, hshift, -⟩ := hc _ D₀.mem
  rw [hu] at hx
  have hclass := ((diagramInnerClass D₀.face.small).2.2 _ _ _ t.ambient_regular).2.2.2
    ⟨a₀.Ybar, a₀.source⟩
  have horigin := (Set.ext_iff.mp hclass.2.1 (pr D₀.x)).mp hx
  exact ⟨a₀.Ybar, a₀.source, hu, hz, pr D₀.x, horigin, Z', ht, hshift⟩

/-- It suffices to read the toral point of the given exponential product. -/
def toralShift (hb : IsQuasiSplit b₀.group)
    (hs : t.geometricSource = L.sourcePoint B₀.parameter.product.x B₀.parameter.product.y) :
    D₀.ToralShift t := by
  apply Nonempty.some
  apply D₀.exists_toralShift t hb
  rw [hs]
  obtain ⟨-, -, -, -, -, -, hm⟩ := diagramUnramifiedParameter A r hb
  exact (hm _ _ _).1.mp ⟨B₀.parameter.product.r, B₀.parameter.product.represents⟩

namespace ToralShift
variable {D₀ t} (J : D₀.ToralShift t)

/-- Use the same central translation for the finite shift and the integral. -/
def finiteShift : t.FiniteShift D₀.shift.small B₀.parameter.product.Y where
  Ybar := J.Ybar
  source := J.source
  Zbar := B₀.parameter.q.2
  central := J.central
  Z := J.Z₀
  transports := J.transports
  parameter := by
    rw [← J.barred]
    exact B₀.parameter.parameter

/-- The shift used to refine the common class indices. -/
def shift : D₀.Shift where
  u := t.barDerived
  v := t.barCenter
  w := t.ambientCenter
  regular := t.ambient_regular
  Ybar := J.Ybar
  source := J.source
  barred := J.barred
  central := J.central
  X₀ := J.X₀
  origin := J.origin
  Z₀ := J.Z₀
  transports := J.transports
  base := J.base

def refined : D₀.Refined := ⟨J.shift, J.shift.shifted.exists_projection.some⟩

theorem shifted_eq : J.refined.toShift.shifted = J.finiteShift.shifted J.origin := rfl

end ToralShift

namespace ToralShift
open LocalGalois
private local instance : NontriviallyNormedField F := localNormedField F
private local instance : IsUltrametricDist F := localNormedField_ultrametric F
private local instance : CompleteSpace F := localNormedField_complete F

variable {D₀} [IsGalois F N] [IsScalarTower F N (SeparableClosure F)]
  {T₀ W₀ : CommGroupScheme (Spec (CommRingCat.of F))}
  {R₂ : DiagramRootChart D₀.face.small.lattice (SeparableClosure F) T}
  {h₀ : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F N)).obj T).toGrp}
  {t₀ : DiagramTorusMatch (R₂.descend h₀)} (J : D₀.ToralShift t₀)
  (G : D₀.face.GeometricChart R₂ J.X₀ T₀ W₀)
  {K : Type} [NormedField K] [Algebra F K] [CharZero K] [IsUltrametricDist K]
  [CompleteSpace K] [FiniteDimensional F K] [IsGalois F K]
  [Algebra K (SeparableClosure F)] [IsScalarTower F K (SeparableClosure F)]
  (hS : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T).toGrp)
  (hT : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj T₀).toGrp)
  (hp : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj D₀.upper.pin.torus).toGrp)
  (hW : IsSplitTorus ((CommGroupScheme.baseChange (algebraBaseMap F K)).obj W₀).toGrp)
  (hc : Continuous (algebraMap F K)) (hK : ∀ z : K, ‖z‖ = spectralNorm F K z)
  (ho : 2 < residueChar F)

/-- The common chart can be formed at any simultaneous splitting stage. -/
def chart : J.refined.toShift.shifted.PinnedChart T₀ :=
  G.chart J.finiteShift J.origin hS hT hp hW hc hK ho

/-- Each surviving twist supplies the transporter for this very chart. -/
def coordinates (i : D₀.Twists)
    (P₀ : J.refined.toShift.shifted.TorusPlacement (J.refined.schemeInclusion i)) :
    (J.chart G hS hT hp hW hc hK ho).AmbientCoordinates P₀ :=
  G.transportedCoordinates Y J.finiteShift J.origin hS hT hp hW hc hK ho P₀
    (D₀.transport (D₀.z i)).2.1

end ToralShift
end CommonTwists
end Langlands.Endoscopy.Weighted.Unramified
