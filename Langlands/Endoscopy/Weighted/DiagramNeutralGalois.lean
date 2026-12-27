import Langlands.Endoscopy.Weighted.DiagramNeutralAction
import Langlands.Endoscopy.Weighted.DiagramNeutralSubsystem
import Langlands.GroupScheme.Torus.LatticeGaloisContinuityProof

/-! # Galois action on the endoscopic roots of the barred cover -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted
open GroupScheme LocalDuality Nonstandard CentralProjection

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
attribute [local instance] twistedLeviTopology
open GaloisPointComparison DiagramReferenceCoordinates

open Multiplicative Langlands.LinearAlgebra.RootDatumEllipticDescent

namespace DiagramNeutralAction

/-- An injective lattice map to a representation determines the group law on
any lifts of its operators to root datum automorphisms. -/
def ofLifts {A : BasedDatum.{0,0,0}} {κ : Multiplicative A.Y →* ℂˣ}
    {Γ L : Type} [Group Γ] [AddCommGroup L] (ρ : Representation ℤ Γ L)
    (f : A.Y →ₗ[ℤ] L) (hf : Function.Injective f) (a : Γ → A.datum.Aut)
    (ha : ∀ σ y, f ((a σ).coweightEquiv.symm y) = ρ σ (f y))
    (hs : ∀ σ i, κ (ofAdd (A.datum.coroot i)) = 1 ↔
      κ (ofAdd (A.datum.coroot ((a σ).indexEquiv i))) = 1) : DiagramNeutralAction A κ Γ := by
  have ext (x y : A.datum.Aut) (he : ∀ z, f (x.coweightEquiv.symm z) = f (y.coweightEquiv.symm z)) :
      x = y := by
    apply RootPairing.Equiv.coweightHom_injective A.datum
    apply MulOpposite.unop_injective
    change x.coweightEquiv = y.coweightEquiv
    have hs' : x.coweightEquiv.symm = y.coweightEquiv.symm := LinearEquiv.ext fun z => hf (he z)
    exact congrArg LinearEquiv.symm hs'
  refine ⟨⟨⟨a, ?_⟩, ?_⟩, hs⟩
  · apply ext
    intro y
    rw [ha, map_one]
    exact congrArg f ((LinearEquiv.symm_apply_eq _).mpr rfl).symm
  · intro σ τ
    apply ext
    intro y
    rw [DiagramActionsProof.cw_symm_mul, ha, ha, ha, map_mul]
    rfl

end DiagramNeutralAction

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
local notation "𝔸" => CommAlgCat.of F (SeparableClosure F)

namespace DiagramOriginalDirection.Barred
attribute [local instance] affineEndo finiteEndo finiteAmbient


variable {V : DiagramOriginalDirection Q P} {t : V.secondPin.rootDatum.Base}
  (R : V.Barred t) (E : DiagramOriginalPinning T)

private abbrev initialBase (Q : DiagramUnramified O ε) := (firstPin Q).base
local notation "C₁" => E.refCoords Q (initialBase Q)
local notation "M₁" => DiagramPinned.datum (sourcePinned Q (initialBase Q))

local notation "L₀" => R.fixedLattice E (initialBase Q)

local notation "A₀" => Comparison.upper R

/-- The dual element restricted to the cocharacter lattice of the simply
connected derived cover of the barred centralizer. -/
def kappa (s : E.datum.Y →+ Additive ℂˣ) : Multiplicative (A₀).source.datum.Y →* ℂˣ :=
  (s.comp (((L₀).g.comp (A₀).map.e).toAddMonoidHom)).toMultiplicative

theorem kappa_coroot (s : E.datum.Y →+ Additive ℂˣ) (i : (A₀).source.datum.I) :
    R.kappa E s (ofAdd ((A₀).source.datum.datum.coroot i)) =
      (s ((L₀).g (R.group.datum.datum.coroot ((A₀).map.index i)))).toMul :=
  congrArg (fun y => (s ((L₀).g y)).toMul) ((A₀).map.cover.coroots i)

/-- Map from the covering lattice to the geometric cocharacters of the
actual fixed torus of the diagram. -/
def fixedMap : (A₀).source.datum.Y →ₗ[ℤ] cocharacterLattice ((𝕋).obj Q.torus.W) :=
  R.comparison.e.coweightEquiv.toLinearMap.comp (A₀).map.e

theorem fixedMap_injective : Function.Injective R.fixedMap :=
  R.comparison.e.coweightEquiv.injective.comp (A₀).map.injective

variable {R E} {s : E.datum.Y →+ Additive ℂˣ}

private theorem exists_lift (U : (L₀).Tests (evaluation Q) s) (σ : Ω ≃ₐ[F] Ω) :
    ∃ a : (A₀).source.datum.datum.Aut,
      (∀ y, R.fixedMap (a.coweightEquiv.symm y) =
        cocharacterLattice.galoisRepresentation F Ω Q.torus.W σ (R.fixedMap y)) ∧
      ∀ i, R.kappa E s (ofAdd ((A₀).source.datum.datum.coroot i)) = 1 ↔
        R.kappa E s (ofAdd ((A₀).source.datum.datum.coroot (a.indexEquiv i))) = 1 := by
  obtain ⟨w, hw⟩ := (sourcePinned Q (initialBase Q)).actualAction σ
  obtain ⟨u, hu⟩ := (V.targetPinned t).comparedAction R.group R.comparison σ
  obtain ⟨v, hv⟩ := (A₀).map.liftStar σ u
  let a := v.val * (pinningStar (A₀).source.pin σ).val
  let b := u.val * (pinningStar R.group.pin σ).val
  let c := w.val * (pinningStar (sourcePinned Q (initialBase Q)).pin σ).val
  refine ⟨a, fun y => ?_, fun i => ?_⟩
  · exact (congrArg R.comparison.e.coweightEquiv (hv y).symm).trans (hu _)
  have hπ (x : E.datum.Y) : (C₁).projection ((C₁).originalAction Q σ x) =
      c.coweightEquiv.symm ((C₁).projection x) := by
    obtain ⟨x, rfl⟩ := ((C₁).original Q).surjective x
    let z := diagramPush ((GroupScheme.baseChange (algebraBaseMap F Ω)).map Q.pair.π) x
    have hx : (C₁).projection ((C₁).original Q x) = z :=
      ((C₁).projection_original Q x).trans (E.endoscopic Q _ z)
    exact ((C₁).originalAction_projection Q σ x).trans ((E.endoscopic Q _ _).trans
      ((hw z).symm.trans (congrArg c.coweightEquiv.symm hx.symm)))
  have hs (y : R.group.datum.Y) : (L₀).π ((L₀).g (b.coweightEquiv.symm y)) =
      c.coweightEquiv.symm ((L₀).π ((L₀).g y)) := by
    have he : (C₁).originalAction Q σ ((L₀).g y) = (L₀).g (b.coweightEquiv.symm y) :=
      ((C₁).originalAction_fixed Q σ (R.comparison.e.coweightEquiv y)).trans
        (congrArg ((C₁).fixed Q) (hu y).symm)
    exact (congrArg (C₁).projection he.symm).trans (hπ _)
  have hi : (A₀).map.index (a.indexEquiv i) = b.indexEquiv ((A₀).map.index i) := by
    apply R.group.datum.datum.coroot.injective
    erw [← (A₀).map.cover.coroots, coroot_indexEquiv, coroot_indexEquiv,
      ← (A₀).map.cover.coroots]
    exact (hv _).symm
  rw [R.kappa_coroot, R.kappa_coroot, hi]
  exact U.stable (R.fixedReflections E (initialBase Q)) c b hs _

/-- The ordinary action on the cover restricts to the neutral roots and
hence determines their based action. -/
def neutralAction (U : (L₀).Tests (evaluation Q) s) :
    DiagramNeutralAction (A₀).source.datum (R.kappa E s) (Ω ≃ₐ[F] Ω) :=
  DiagramNeutralAction.ofLifts (cocharacterLattice.galoisRepresentation F Ω Q.torus.W)
    R.fixedMap R.fixedMap_injective (fun σ => (exists_lift U σ).choose)
    (fun σ => (exists_lift U σ).choose_spec.1) (fun σ => (exists_lift U σ).choose_spec.2)

theorem neutralAction_apply (U : (L₀).Tests (evaluation Q) s) (σ : Ω ≃ₐ[F] Ω)
    (y : (A₀).source.datum.Y) : R.fixedMap (((neutralAction U).act σ).coweightEquiv.symm y) =
      cocharacterLattice.galoisRepresentation F Ω Q.torus.W σ (R.fixedMap y) :=
  (exists_lift U σ).choose_spec.1 y

/-- A single finite subextension suffices to trivialize the based action. -/
theorem neutralAction_finite (U : (L₀).Tests (evaluation Q) s) :
    ∃ L : IntermediateField F Ω, FiniteDimensional F L ∧
      ∀ σ : Ω ≃ₐ[F] Ω, (∀ x ∈ L, σ x = x) → (neutralAction U).star σ = 1 := by
  obtain ⟨L, hL, he⟩ := torusLatticeGaloisContinuity F Ω Q.torus.W
    (GaloisPinningData.isSplitTorus_separableClosure _ Q.torus.maximal.1)
  refine ⟨L, hL, fun σ hσ => ?_⟩
  have hh (y : (A₀).source.datum.Y) :
      ((neutralAction U).act σ).coweightEquiv.symm y = y := by
    apply R.fixedMap_injective
    rw [neutralAction_apply, (he σ hσ).2]
    rfl
  have h : (neutralAction U).restrict σ = 1 := by
    apply RootPairing.Equiv.coweightHom_injective
    apply MulOpposite.unop_injective
    apply LinearEquiv.ext
    intro y
    change ((neutralAction U).act σ).coweightEquiv y = y
    exact ((LinearEquiv.symm_apply_eq _).mp (hh y)).symm
  apply Subtype.ext
  change basedProj _ ((neutralAction U).restrict σ) = 1
  rw [h, map_one]

end DiagramOriginalDirection.Barred
end Langlands.Endoscopy.Weighted
