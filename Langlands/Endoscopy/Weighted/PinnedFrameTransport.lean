import Langlands.Endoscopy.Weighted.PinnedFrameNorm
import Langlands.Endoscopy.Weighted.PinnedFrameTangent
import Langlands.Endoscopy.Weighted.DiagramOriginalPosition

/-! # Transport from geometric Jordan coordinates to the actual covering Levi -/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj ValuativeRel TensorProduct
namespace Langlands.Endoscopy.Weighted
open GroupScheme RationalLie GeometricLie
open scoped GroupScheme.Lie.FieldLie RationalLie
open private identity_lie identity_projection from Langlands.Endoscopy.Weighted.PinnedFrameOrigin
set_option maxHeartbeats 3500000
set_option maxRecDepth 6000
set_option synthInstance.maxHeartbeats 230000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Unramified
open GroupScheme GaloisPointComparison CharZeroLocalField LocalGalois LocalGalois.Separable
  Langlands.AlgebraicGeometry.PointTopology
open CentralizerArrangement.CoverCells.Heights.Measures DiagramUnramifiedCharts
attribute [local instance] diagramTopology affineGroup twistedLeviTopology PinnedField.topology
open RationalLie GeometricLie ActionOrbital CentralProjection
attribute [local instance] centralizerAction centralizerLieRing centralizerLieAlgebra

universe a b d e w
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {D : DiagramReference F}
  {P : InducedRegular.{a,b,d,0,e,0} F}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {Y : Type w} {A : TwistedSpace (rationalPoints G) Y} {U : TwistedUnit A}
  {m : D.G ⟶ G} {V : TwistedUnit P.R.space}
  {T : TwistedLeviModel A U m} {E : TwistChart U V}

namespace PinnedLevi.GeometricTarget.CompactFamily
open Langlands.Geometry.Building TwistedConjugacy DiagramTwistedPointProof
open DiagramFrame.Logarithm.Parameter.Family

variable {J : PinnedLevi T E} {L : PinnedField T} {C : Correction L}
  {W : GeometricTarget J C} {j : P.L.rows.regular} {hp : D.HasPinning}
  {I : DiagramJordan D (W.point (P.L.q j.val))}
  {x : C.O.diagramLocus (W.point (P.L.q j.val))} {Q : DiagramFrame D}
  {K : W.CompactFamily j hp I x Q} {i : {k // K.pairs.survives k}}
  {R : K.Descent i} {H : R.Covers} {V₀ : H.Bases}

namespace Descent.Covers.Bases
variable {m₀ a₀ h₀ b₀ g₀ : DiagramPinned F (SeparableClosure F)}
  {L₀ : DiagramLieData m₀ a₀ h₀ b₀ g₀} {k₀ : m₀.group ⟶ D.H}
  {I₀ : DiagramInnerData L₀ V₀.pair.p} {U₀ : Q.PinTorus I m₀ k₀}
attribute [local instance] DiagramFrame.affineU DiagramFrame.affineW DiagramFrame.affineS
local notation "Ω" => SeparableClosure F
local notation "𝕋" => CommGroupScheme.baseChange (algebraBaseMap F Ω)

/-- Transport on the two geometric tori, using the placement of the
torsion factor itself in the source centralizer. -/
structure Transport (I₀ : DiagramInnerData L₀ V₀.pair.p) (U₀ : Q.PinTorus I m₀ k₀) where
  ambient : I₀.AmbientTransport V₀.pair.n V₀.pair.t H.base.cover
  fixed : V₀.FixedTorus
  square : ∀ y, ambient.e.coweightEquiv.symm y ≫ fixed.realize.c.inv ≫
    (𝕋).map (Additive.ofMul (Q.w ≫ Q.π)) ≫ U₀.c.hom = L₀.T.π (L₀.C.g y)

namespace Transport
variable (B : Transport (V₀ := V₀) I₀ U₀) (t : U₀.RegularTangent K.log L₀)

abbrev extension := B.ambient.extension V₀.pair.lower.chamber
abbrev shift := V₀.pair.shift B.extension

theorem norm : B.shift.NormCoordinates (Q.w ≫ Q.π) U₀.coord B.fixed.coord :=
  (B.shift.norm_iff B.fixed.realize U₀.realization).mpr B.square

theorem lower_mem : R.placement.lower.x ∈ stableToralClass V₀.pair.n.pin
    (B.shift.point t.u t.v t.w) := by
  rw [← R.placement.parameter_eq, ← B.fixed.image]
  apply B.fixed.realize.mem
  apply B.shift.recover B.norm
  intro χ
  have hq : Lie.targetMapLinear (Q.w ≫ Q.π) F (K.log.norm.j K.log.Y) = K.log.Y := by
    rw [← K.log.norm.forward, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  rw [hq, t.split t.x t.y]
  exact DFunLike.congr_fun t.coord χ

theorem central : B.shift.CentralOver (R.placement.lower.f ≫ (H.attached i).large) :=
  B.ambient.centralOver V₀.pair.lower.chamber (V₀.pair.cover.matchedRoots V₀.pair.here)
    (V₀.pair.aligned.ambient V₀.pair.here) V₀.pair.projects

/-- Rational coordinates at the prescribed covering lift. Both the
upper point and the lower central summand are fixed in advance. -/
structure Origin (B : Transport (V₀ := V₀) I₀ U₀) (t : U₀.RegularTangent K.log L₀) where
  Ybar : h₀.lie
  source : Ybar ∈ stableToralClass h₀.pin (L₀.barredPoint t.u t.v)
  Zbar : g₀.lie
  central : IsDiagramCentralLie g₀.pin t.w Zbar
  parameter : L₀.IsParameter (Lie.targetMapLinear U₀.j F K.log.Y)
    (stableToralClass h₀.pin (L₀.barredPoint t.u t.v), Zbar)
  transports : B.shift.Transports Zbar H.base.lift.z
  origin : H.base.lift.w ∈ stableToralClass V₀.pair.p.pin (I₀.point (L₀.barredPoint t.u t.v))

theorem exists_origin (hb : IsQuasiSplit b₀.group) : Nonempty (B.Origin t) := by
  obtain ⟨q, ⟨hq, hne, eq, hc, -⟩, -⟩ := t.parameter hb
  rw [eq] at hne
  have h := diagramLeviShift B.shift t.u t.v t.w (t.ambient _) q.2 hc hne
  obtain ⟨Z, hz, -⟩ := h.2.1
  obtain ⟨hZ, hbij, -⟩ := h.2.2 Z hz
  have he := ((diagramInnerClass I₀).2.2 t.u t.v t.w (t.ambient _)).2.2.2 hne
  rw [he.2.1] at hbij
  obtain ⟨w, hw, hwx⟩ := hbij.surjOn (B.lower_mem t)
  have hcentral := B.shift.ambient_central _ (H.attached i).reductive B.central t.w hZ
  obtain ⟨hz', hw'⟩ := H.base.lift.split_unique (z := Z) (w := w) hcentral hwx
  obtain ⟨Ybar, hy⟩ := hne
  refine ⟨Ybar, hy, q.2, hc, ?_, hz' ▸ hz, hw' ▸ hw⟩
  rw [← eq]
  exact hq

namespace Origin
variable {B t} (O : B.Origin t)

def shifted : ShiftedClass V₀.pair.p H.base.lift.w where
  m := m₀
  a := a₀
  h := h₀
  b := b₀
  g := g₀
  n := V₀.pair.n
  L := L₀
  I := I₀
  D := B.shift
  u := t.u
  v := t.v
  w := t.w
  regular := t.ambient _
  Ybar := O.Ybar
  source := O.source
  origin := O.origin
  Zbar := O.Zbar
  central := O.central
  Z := H.base.lift.z
  transports := O.transports

def pinned : Attached.PinnedShift R.placement.lower H.base where
  M := V₀.pair.p
  top := Iso.refl _
  u := H.base.lift.w
  lift := identity_lie _
  shift := O.shifted
  e := Iso.refl _
  base := (identity_lie _).trans H.base.lift.image.symm
  proj := identity_projection H.base.cover.f

theorem integral : O.pinned.Integral := by
  apply O.pinned.integral_of_lower V₀.torus (CommGroupScheme.groupHom V₀.pair.lower.e.inv)
  exact (Category.comp_id V₀.pair.n.pin.inclusion).trans V₀.pair.lower.inverse

theorem adjoints (ext : PinnedLeviExtensionStatement) (hl : H.Levels) :
    Nonempty (H.AdjointFamily O.pinned) :=
  H.exists_adjointFamily _ ext V₀.pair.aligned.upper_chamber O.integral hl

end Origin

include B in
/-- A common integral shift with rational coordinates on the prescribed
cover, from comparisons at a single surviving frame. -/
theorem exists_family (p : DiagramOriginalPosition T)
    (M : U₀.OrbitMatch (p.original J.action) L₀) (hn : D.HasRootNorms)
    (hs : DiagramTwistedSupportStatement) (hr : (p.original J.action).AmbientRegular
      (W.point (P.L.q j.val))) (hb : IsQuasiSplit b₀.group)
    (ext : PinnedLeviExtensionStatement) (hl : H.Levels) :
    ∃ t : U₀.RegularTangent K.log L₀, ∃ O : B.Origin t,
      O.pinned.M.RationalChamber ∧ O.pinned.shift.n.RationalChamber ∧
        O.pinned.shift.D.Based ∧ O.pinned.Integral ∧ Nonempty (H.AdjointFamily O.pinned) := by
  obtain ⟨t⟩ := M.exists_regularTangent K.log (p.lift J.action) hs hr (D.bounds_of_norms T hn).2
  obtain ⟨O⟩ := B.exists_origin t hb
  exact ⟨t, O, V₀.pair.aligned.upper_chamber, V₀.pair.lower.chamber,
    V₀.pair.based B.extension, O.integral, O.adjoints ext hl⟩

end Transport
end Descent.Covers.Bases
end PinnedLevi.GeometricTarget.CompactFamily
end Unramified
end Langlands.Endoscopy.Weighted
