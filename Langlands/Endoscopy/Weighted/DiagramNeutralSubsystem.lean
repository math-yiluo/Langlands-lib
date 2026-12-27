import Langlands.Endoscopy.Weighted.DiagramSignedRows
import Langlands.Endoscopy.Weighted.DiagramEndoscopicSubsystem

/-! # The barred subsystem cut out by the endoscopic element -/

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

private abbrev base₀ (Q : DiagramUnramified O ε) := (firstPin Q).base
local notation "C₁" => E.refCoords Q (base₀ Q)
local notation "M₁" => DiagramPinned.datum (sourcePinned Q (base₀ Q))

local notation "L₀" => R.fixedLattice E (base₀ Q)

variable (Q) in
/-- Evaluation on the endoscopic centralizer torus at the given geometric point. -/
def evaluation : (M₁).X →+ Additive Ωˣ :=
  LocalExp.pointValue (T := (𝕋).obj Q.pair.B)
    (rationalCoeffEquiv Ω (baseChanged F Ω Q.pair.B.toGrp)
      ((baseChangeCoeffEquiv F Ω Q.pair.B.toGrp).symm Q.pair.e))

/-- Realization of the neutral subsystem. The first and barred systems
are tested separately against the same dual element. -/
structure NeutralData where
  dual : E.datum.Y →+ Additive ℂˣ
  pairs : (L₀).FirstPairs (evaluation Q) dual
  h : DiagramPinned F Ω
  quasiSplit : IsQuasiSplit h.group
  ident : h.datum.Y ≃ₗ[ℤ] corootLattice R.group.datum
  action : ∀ σ : Ω ≃ₐ[F] Ω, ∃ w : h.datum.datum.weylGroup, ∀ y,
    R.comparison.e.coweightEquiv
      (ident ((w.val * (pinningStar h.pin σ).val).coweightEquiv.symm y)).val =
      cocharacterLattice.galoisRepresentation F Ω Q.torus.W σ
        (R.comparison.e.coweightEquiv (ident y).val)
  embed : h.datum.I → R.group.datum.I
  image : Set.range embed = {j | (dual ((L₀).g (R.group.datum.datum.coroot j))).toMul = 1}
  root : ∀ k y, h.datum.datum.root' k y = R.group.datum.datum.root' (embed k) (ident y).val
  coroot : ∀ k, (ident (h.datum.datum.coroot k)).val = R.group.datum.datum.coroot (embed k)

private def pullback (χ : (M₁).X) : characterLattice ((𝕋).obj D.T) :=
  D.quotientMap ≫ characterLattice.congr Q.pair.d χ

private theorem value (χ : (M₁).X) : diagramCharacterValue (pullback (Q := Q) χ) Q.coordinate.ν =
    ((evaluation Q χ).toMul : Ω) := by
  rw [pullback, DiagramReferenceRegular.pull]
  refine (congrArg (diagramCharacterValue (characterLattice.congr Q.pair.d χ))
    Q.coordinate.image).trans ?_
  rw [← DiagramReferenceRegular.pull, characterLattice.congr_apply, Iso.hom_inv_id_assoc]
  rfl

private theorem orbit {α : E.datum.I} {χ : (M₁).X} (h : IsDiagramNorm (L₀).toralMaps α χ)
    (x : E.datum.Y) : latticePairing _ (pullback (Q := Q) χ) (E.coord x) =
      diagramRootSum (D := E.datum) E.θ (Function.minimalPeriod E.θ.indexEquiv α) α x := by
  have ht (y : (M₁).Y) : (C₁).target y = cocharacterLattice.congr Q.pair.d y := rfl
  have he : (C₁).target ((C₁).projection x) = E.coord x ≫ D.quotientMap :=
    (C₁).target.apply_symm_apply _
  have hp : latticePairing _ (characterLattice.congr Q.pair.d χ)
      ((C₁).target ((C₁).projection x)) = (M₁).datum.toLinearMap χ ((C₁).projection x) := by
    rw [ht, latticePairing_congr]
    change _ = (firstPin Q).rootDatum.toLinearMap χ _
    rw [(firstPin Q).isRootDatum.1]
    rfl
  refine Eq.trans ?_ (hp.trans (h x))
  rw [he, pullback, latticePairing_apply, latticePairing_apply]
  exact congrArg (gmEndEquiv Ω) (Category.assoc _ _ _).symm

variable {R E} {gamma : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}

/-- Transport the signed test through the specified conjugation of the endoscopic torus. -/
theorem centralizerTest
    (hr : E.Signed R.group.datum (R.inclusion (base₀ Q) (C₁)) Q.coordinate.ν gamma) :
    HasDiagramCentralizerRoots (L₀).toral (evaluation Q) := by
  unfold HasDiagramCentralizerRoots
  rw [hr.1]
  apply congrArg (Set.image _)
  ext α
  obtain ⟨χ, hn, -⟩ := DiagramAmbientRegular.existsUnique_norm (L₀).toralMaps α
  constructor
  · rintro ⟨ρ, hρ, he⟩
    refine ⟨χ, hn, ?_⟩
    have hu : pullback (Q := Q) χ = ρ := by
      have hs := GaloisPinningData.isSplitTorus_separableClosure D.T D.maxT.1
      have : (latticePairing ((𝕋).obj D.T)).IsPerfPair := hs.isPerfPair_latticePairing
      apply (LinearMap.IsPerfPair.bijective_left (latticePairing _)).injective
      apply LinearMap.ext
      intro y
      obtain ⟨x, rfl⟩ := E.coord.surjective y
      exact (orbit R E hn x).trans (hρ x).symm
    exact (value (Q := Q) χ).symm.trans ((congrArg
      (fun ψ => diagramCharacterValue ψ Q.coordinate.ν) hu).trans he)
  · rintro ⟨ψ, hψ, he⟩
    exact ⟨_, orbit R E hψ, (value (Q := Q) ψ).trans he⟩

namespace NeutralData
variable (N : R.NeutralData E)

def restricted (hr : E.Signed R.group.datum (R.inclusion (base₀ Q) (C₁)) Q.coordinate.ν gamma) :
    R.RestrictedRoots E :=
  let u := fun i => Classical.choice (N.pairs.entry (centralizerTest hr) i)
  { ambient := fun i => (u i).a
    row := fun i => (u i).row
    barredIndex := fun i => (u i).j
    indivisible := fun i => (u i).indivisible
    first := fun i => (u i).first
    firstCoroot := fun i => (u i).coroot
    barred := fun i => (u i).barred }

def subsystem (hr : E.Signed R.group.datum (R.inclusion (base₀ Q) (C₁)) Q.coordinate.ν gamma) :
    R.Subsystem E where
  toRestrictedRoots := N.restricted hr
  h := N.h
  quasiSplit := N.quasiSplit
  ident := N.ident
  action := N.action
  embed := N.embed
  image := by
    have ht := N.pairs.tests (centralizerTest hr)
    let u := N.restricted hr
    refine N.image.trans (ht.image (R.fixedReflections E (base₀ Q)) u.barredIndex ?_).symm
    exact fun i => (L₀).onRay i _ _ (u.row i) (u.first i) (u.barred i)
  root := N.root
  coroot := N.coroot

end NeutralData
end DiagramOriginalDirection.Barred
end Langlands.Endoscopy.Weighted
