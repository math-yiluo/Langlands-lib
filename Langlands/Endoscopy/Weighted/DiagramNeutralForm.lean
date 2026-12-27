import Langlands.Endoscopy.Weighted.DiagramNeutralGalois
import Langlands.Endoscopy.Weighted.DiagramPinnedForm

/-! # Realizing the neutral subsystem of the barred cover -/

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

open Langlands.Ngo

namespace DiagramNeutralAction
variable {F : Type} [Field F] {A : BasedDatum.{0,0,0}}
  {κ : Multiplicative A.Y →* ℂˣ}
  (S : DiagramNeutralAction A κ (SeparableClosure F ≃ₐ[F] SeparableClosure F))

/-- Realization of the based action constructed on the neutral subsystem. -/
structure Form where
  h : DiagramPinned F (SeparableClosure F)
  e : RootPairing.Equiv h.datum.datum (kappaRootDatum A κ)
  quasiSplit : IsQuasiSplit h.group
  based : ∀ i, i ∈ h.datum.simple ↔ e.indexEquiv i ∈ (base A κ).support
  star : ∀ σ y, e.coweightEquiv.symm ((pinningStar h.pin σ).val.coweightEquiv.symm y) =
    (S.star σ).val.coweightEquiv.symm (e.coweightEquiv.symm y)

theorem form [CharZero F] (hf : DiagramPinnedFormStatement)
    (h : ∃ L : IntermediateField F (SeparableClosure F), FiniteDimensional F L ∧
      ∀ σ : SeparableClosure F ≃ₐ[F] SeparableClosure F, (∀ x ∈ L, σ x = x) → S.star σ = 1) :
    Nonempty S.Form := by
  obtain ⟨m, e, hq, hb, hs⟩ := hf F (kappaDatum A κ (base A κ)) S.star h
  exact ⟨m, e, hq, hb, hs⟩

namespace Form
variable {S} (J : S.Form)

theorem coroot (i : J.h.datum.I) : J.e.coweightEquiv.symm (J.h.datum.datum.coroot i) =
    A.datum.coroot (J.e.indexEquiv i).val := by
  change _ = (kappaRootDatum A κ).coroot (J.e.indexEquiv i)
  rw [LinearEquiv.symm_apply_eq, RootPairing.Equiv.coweightEquiv_apply,
    RootPairing.Hom.coroot_coweightMap_apply, Equiv.symm_apply_apply]

theorem action (σ : SeparableClosure F ≃ₐ[F] SeparableClosure F) :
    ∃ w : J.h.datum.datum.weylGroup, ∀ y,
      J.e.coweightEquiv.symm ((w.val * (pinningStar J.h.pin σ).val).coweightEquiv.symm y) =
        (S.act σ).coweightEquiv.symm (J.e.coweightEquiv.symm y) := by
  obtain ⟨w, hw⟩ := S.ordinary σ
  obtain ⟨u, hu, he⟩ := DiagramLieCoverLattice.weyl_to_A
    (A := J.h.datum) (G := kappaDatum A κ (base A κ))
    J.e.coweightEquiv.symm.toLinearMap J.e.indexEquiv J.e.root'_coweightEquiv J.coroot w.property
  refine ⟨⟨u, hu⟩, fun y => ?_⟩
  rw [DiagramActionsProof.cw_symm_mul, ← hw, DiagramActionsProof.cw_symm_mul, ← J.star]
  exact (he _).symm

end Form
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

private abbrev defaultBase (Q : DiagramUnramified O ε) := (firstPin Q).base
local notation "C₁" => E.refCoords Q (defaultBase Q)
local notation "M₁" => DiagramPinned.datum (sourcePinned Q (defaultBase Q))

local notation "L₀" => R.fixedLattice E (defaultBase Q)

local notation "A₀" => Comparison.upper R

variable {R E} {s : E.datum.Y →+ Additive ℂˣ}
  {tests : (R.fixedLattice E (defaultBase Q)).Tests (evaluation Q) s}

/-- The identification is induced by the covering lattice, and the endoscopic
indices are the actual roots trivial on the restricted dual element. -/
def ofForm (hp : (L₀).FirstPairs (evaluation Q) s) (J : (neutralAction tests).Form) : R.NeutralData E where
  dual := s
  pairs := hp
  h := J.h
  quasiSplit := J.quasiSplit
  ident := J.e.coweightEquiv.symm.trans (A₀).map.corootEquiv
  action σ := by
    obtain ⟨w, hw⟩ := J.action σ
    refine ⟨w, fun y => ?_⟩
    exact (congrArg R.fixedMap (hw y)).trans (neutralAction_apply tests σ _)
  embed k := (A₀).map.index (J.e.indexEquiv k).val
  image := by
    ext j
    constructor
    · rintro ⟨k, rfl⟩
      exact (R.kappa_coroot E s (J.e.indexEquiv k).val).symm.trans (J.e.indexEquiv k).property
    · intro hj
      obtain ⟨i, rfl⟩ := (A₀).map.index.surjective j
      let q : KappaRoot (A₀).source.datum (R.kappa E s) := ⟨i, (R.kappa_coroot E s i).trans hj⟩
      exact ⟨J.e.indexEquiv.symm q, congrArg (fun l => (A₀).map.index l.val)
        (J.e.indexEquiv.apply_symm_apply q)⟩
  root k y := (J.e.root'_coweightEquiv k y).symm.trans
    ((A₀).map.cover.roots (J.e.indexEquiv k).val (J.e.coweightEquiv.symm y)).symm
  coroot k := (congrArg (A₀).map.e (J.coroot k)).trans ((A₀).map.cover.coroots _)

theorem exists_neutral (hf : DiagramPinnedFormStatement) (hp : (L₀).FirstPairs (evaluation Q) s)
    {gamma : D.H.affinePoints 𝔸}
    (hr : E.Signed R.group.datum (R.inclusion (defaultBase Q) (C₁)) Q.coordinate.ν gamma) :
    ∃ N : R.NeutralData E, N.dual = s := by
  let W := hp.tests (centralizerTest hr)
  obtain ⟨J⟩ := (neutralAction W).form hf (neutralAction_finite W)
  exact ⟨ofForm hp J, rfl⟩

end DiagramOriginalDirection.Barred
end Langlands.Endoscopy.Weighted
