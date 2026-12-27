import Langlands.Endoscopy.Weighted.DiagramTorusActions
import Langlands.Endoscopy.Weighted.DiagramCoverRows

/-! # The three covers at an unramified diagram -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted
open GroupScheme LocalDuality Nonstandard

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
attribute [local instance] twistedLeviTopology

universe v w z

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {D : DiagramReference F} {Z : DiagramCentralCocycle D} {X : Type v}
  {B : TwistedSpace (D.G.affinePoints (CommAlgCat.of F (SeparableClosure F))) X}
  {O : DiagramOrigin Z B} {ε : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {Y : Type w} {A : TwistedSpace (rationalPoints G) Y} {U : TwistedUnit A}
  {iM : D.G ⟶ G} {T : TwistedLeviModel A U iM}
  {H : Type z} [Group H] [TopologicalSpace H] {r : rationalPoints G →* H} {j : Y → H}
  {Q : DiagramUnramified O ε} {P : CentralizerPoint T r j}

local notation "Ω" => SeparableClosure F
local notation "𝕋" => CommGroupScheme.baseChange (algebraBaseMap F (SeparableClosure F))

namespace DiagramOriginalDirection
attribute [local instance] affineEndo finiteEndo finiteAmbient
variable {V : DiagramOriginalDirection Q P} {t : V.secondPin.rootDatum.Base}

/-- The three geometric covers and the inverse endoscopic identification
in barred coordinates. Only the endoscopic correction is required. -/
structure Barred.Covers (R : V.Barred t) (s : (firstPin Q).rootDatum.Base) where
  a : DiagramPinned F Ω
  h : DiagramPinned F Ω
  b : DiagramPinned F Ω
  v₀ : DiagramPinned F Ω
  first : DiagramDerivedCover a (sourcePinned Q s)
  second : DiagramDerivedCover b h
  upper : DiagramDerivedCover v₀ R.group
  based : ∀ i, i ∈ v₀.datum.simple ↔ upper.index i ∈ R.group.datum.simple
  ident : h.datum.Y ≃ₗ[ℤ] v₀.datum.Y
  action : ∀ σ : Ω ≃ₐ[F] Ω, ∃ w : h.datum.datum.weylGroup, ∀ y,
    R.comparison.e.coweightEquiv
      (upper.e (ident ((w.val * (pinningStar h.pin σ).val).coweightEquiv.symm y))) =
      cocharacterLattice.galoisRepresentation F Ω Q.torus.W σ
        (R.comparison.e.coweightEquiv (upper.e (ident y)))

namespace Barred.Covers

variable {R : V.Barred t} {s : (firstPin Q).rootDatum.Base}
  (p : R.Covers s) {M : BasedDatum.{0,0,0}}
  (C : DiagramReferenceCoordinates D M (sourcePinned Q s).datum)

def tori : DiagramCoverTori M (sourcePinned Q s) p.a p.h p.b R.group p.v₀ :=
  let c := Classical.choice (diagramUnramifiedCoordinates Q C)
  { θ := C.θ
    n := c.n
    π := C.projection
    quotient := c.quotient
    «ι» := (C.fixed Q).comp R.comparison.e.coweightEquiv.toLinearMap
    injective := c.injective.comp R.comparison.e.coweightEquiv.injective
    fixed := fun x => by
      rw [LinearMap.range_comp_of_range_eq_top _
        (LinearMap.range_eq_top.mpr R.comparison.e.coweightEquiv.surjective)]
      exact c.image x
    first := p.first
    second := p.second
    upper := p.upper
    ident := p.ident }

variable (he : ∀ y : (sourcePinned Q s).datum.Y, C.endoscopic Q y = y)

include he in
theorem compatible : (p.tori C).Compatible := by
  intro σ
  obtain ⟨w, hw⟩ := (sourcePinned Q s).actualAction σ
  obtain ⟨u, hu⟩ := (V.targetPinned t).comparedAction R.group R.comparison σ
  obtain ⟨k, hk⟩ := p.action σ
  refine ⟨C.originalAction Q σ, w, u, k, ?_, ?_, ?_⟩
  · intro y
    obtain ⟨x, rfl⟩ := (C.original Q).surjective y
    let z := diagramPush ((GroupScheme.baseChange (algebraBaseMap F Ω)).map Q.pair.π) x
    have hx : C.projection (C.original Q x) = z := (C.projection_original Q x).trans (he z)
    exact (C.originalAction_projection Q σ x).trans ((he _).trans
      ((hw z).symm.trans (congrArg
        (w.val * (pinningStar (sourcePinned Q s).pin σ).val).coweightEquiv.symm hx.symm)))
  · intro y
    exact (C.originalAction_fixed Q σ (R.comparison.e.coweightEquiv y)).trans
      (congrArg (C.fixed Q) (hu y).symm)
  · intro y
    exact R.comparison.e.coweightEquiv.injective ((hk y).trans (hu _).symm)

variable (rows : (p.tori C).Rows)

def lie : DiagramLieData (sourcePinned Q s) p.a p.h p.b R.group :=
  rows.lie (p.compatible C he)

def parabolic (ch : V.IsAmbientChamber C t) (E : DiagramOriginalBorel T C)
    (ep : RootPairing.Equiv E.pin.rootDatum M.datum)
    (hp : ∀ y, ep.coweightEquiv y = C.source y ≫ E.chart.hom)
    (hb : C.θ.indexEquiv '' M.simple = M.simple)
    {gamma : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
    (hr : DiagramReferenceRegular (p.lie C he rows) C Q.coordinate.ν gamma) :
    DiagramParabolicCover (p.lie C he rows) p.v₀ :=
  R.parabolicCover s (L := p.lie C he rows) (C := C) (fun _ => rfl) ch E ep hp hb rfl hr
    p.upper.π (RootPairing.Equiv.id _) p.upper.index p.upper.cover p.based
    (rows.indivisible_lie (p.compatible C he)) (fun _ => rfl)

end Barred.Covers
end DiagramOriginalDirection
end Langlands.Endoscopy.Weighted
