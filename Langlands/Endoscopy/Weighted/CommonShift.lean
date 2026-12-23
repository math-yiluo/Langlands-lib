import Langlands.Endoscopy.Weighted.CommonTwists
import Langlands.Endoscopy.Weighted.ShiftedRefinement
import Langlands.Endoscopy.Weighted.DiagramLieParameterProof

/-! # The shifted covering class of the common integral twists -/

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
set_option maxHeartbeats 1200000

namespace CommonTwists
variable {B₀ : IntegralMatching C M j A r gamma u₀} (D₀ : CommonTwists B₀)

/-- Toral parameters on the barred side and a lift of the fixed shifted
vector to the smaller covering Levi, with its actual central translation. -/
structure Shift where
  u : Ω ⊗[ℤ] b₀.datum.Y
  v : DiagramCenter Ω h.datum
  w : DiagramCenter Ω g.datum
  regular : ToralRegular (diagramToralPoint g.datum Ω (diagramSecondCoordinates Ω L.C (u,v,w)))
  Ybar : h.lie
  source : Ybar ∈ stableToralClass h.pin (L.barredPoint u v)
  barred : B₀.parameter.q.1 = stableToralClass h.pin (L.barredPoint u v)
  central : IsDiagramCentralLie g.pin w B₀.parameter.q.2
  X₀ : D₀.upper.lie
  origin : X₀ ∈ stableToralClass D₀.upper.pin (D₀.face.small.point (L.barredPoint u v))
  Z₀ : D₀.lower.lie
  transports : D₀.shift.small.Transports B₀.parameter.q.2 Z₀
  base : D₀.shift.small.shift Z₀ X₀ = D₀.x

/-- Get the toral coordinates from the parameter's descent and lift the
chosen rational vector by the common representative map. -/
theorem exists_shift (hb : IsQuasiSplit b₀.group) : Nonempty D₀.Shift := by
  obtain ⟨⟨ψ, hψ⟩, ⟨s₀, z₀, hz₀⟩, -⟩ := diagramLieParameter L hb
  obtain ⟨-, Z', ρ, pr, ht, ht', -, -, hc, -⟩ := D₀.common
  obtain ⟨he, -, -, he'⟩ := B₀.parameter.descent
  obtain ⟨hr, -, -, hparam⟩ := (he' _ ht').2 s₀ z₀ hz₀
  obtain ⟨-, hq, hz, -⟩ := hparam ψ hψ
  obtain ⟨hx, hshift, -⟩ := hc _ D₀.mem
  rw [hq] at he hx
  have hclass := ((diagramInnerClass D₀.face.small).2.2 _ _ _ hr).2.2.2 he
  have horigin := (Set.ext_iff.mp hclass.2.1 (pr D₀.x)).mp hx
  obtain ⟨Ybar, hy⟩ := he
  exact ⟨⟨_, _, _, hr, Ybar, hy, hq, hz, pr D₀.x, horigin, Z', ht, hshift⟩⟩

namespace Shift
variable {D₀} (H₀ : D₀.Shift)

/-- Shifted class for the smaller covering Levi, with the parameter of
the original matching diagram. -/
def shifted : ShiftedClass D₀.upper H₀.X₀ where
  m := s
  a := c
  h := h
  b := b₀
  g := g
  n := D₀.lower
  L := L
  I := D₀.face.small
  D := D₀.shift.small
  u := H₀.u
  v := H₀.v
  w := H₀.w
  regular := H₀.regular
  Ybar := H₀.Ybar
  source := H₀.source
  origin := H₀.origin
  Zbar := B₀.parameter.q.2
  central := H₀.central
  Z := H₀.Z₀
  transports := H₀.transports

theorem base_eq : H₀.shifted.basePoint = D₀.x := H₀.base

theorem stable_eq : D₀.face.small.classOf B₀.parameter.q.1 =
    GeometricLie.rationalStableOrbit (GeometricLie.extend Ω D₀.upper.group H₀.X₀) := by
  rw [H₀.barred]
  exact H₀.shifted.class_eq

/-- The chosen rational vector is in the shifted locus. -/
theorem shifted_mem : D₀.x ∈ H₀.shifted.locus := H₀.base_eq ▸ H₀.shifted.base_mem

end Shift
end CommonTwists
end Langlands.Endoscopy.Weighted.Unramified
