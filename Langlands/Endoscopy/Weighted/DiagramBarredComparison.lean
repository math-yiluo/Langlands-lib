import Langlands.Endoscopy.Weighted.DiagramCoverExistence
import Langlands.Endoscopy.Weighted.DiagramBarredTori

/-! # Lifting the barred endoscopic comparison through the derived covers -/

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

section Lattice
variable {F K : Type} [Field F] [Field K] [Algebra F K] {a m : DiagramPinned F K}

/-- The covering lattice with its map to the cocharacters of the target. -/
def DiagramDerivedCover.corootEquiv (p : DiagramDerivedCover a m) :
    a.datum.Y ≃ₗ[ℤ] corootLattice m.datum :=
  (LinearEquiv.ofInjective p.e p.injective).trans (LinearEquiv.ofEq _ _ p.image)

theorem DiagramDerivedCover.corootEquiv_symm (p : DiagramDerivedCover a m)
    (y : corootLattice m.datum) : p.e (p.corootEquiv.symm y) = y.val :=
  congrArg Subtype.val (p.corootEquiv.apply_symm_apply y)

end Lattice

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

namespace DiagramOriginalDirection.Barred
attribute [local instance] affineEndo finiteEndo finiteAmbient

variable {V : DiagramOriginalDirection Q P} {t : V.secondPin.rootDatum.Base}
  (R : V.Barred t) {M : BasedDatum.{0,0,0}} (s : (firstPin Q).rootDatum.Base)
  (C : DiagramReferenceCoordinates D M (sourcePinned Q s).datum)

def inclusion : R.group.datum.Y →ₗ[ℤ] M.Y :=
  (C.fixed Q).comp R.comparison.e.coweightEquiv.toLinearMap

local notation "m₁" => sourcePinned Q s

/-- Endoscopic data expressed entirely in the three lower root data. -/
structure Comparison where
  h : DiagramPinned F Ω
  quasiSplit : IsQuasiSplit h.group
  ident : h.datum.Y ≃ₗ[ℤ] corootLattice R.group.datum
  action : ∀ σ : Ω ≃ₐ[F] Ω, ∃ w : h.datum.datum.weylGroup, ∀ y,
    R.comparison.e.coweightEquiv
      (ident ((w.val * (pinningStar h.pin σ).val).coweightEquiv.symm y)).val =
      cocharacterLattice.galoisRepresentation F Ω Q.torus.W σ
        (R.comparison.e.coweightEquiv (ident y).val)
  matchRoot : (m₁).datum.I ≃ h.datum.I
  based : ∀ i, i ∈ (m₁).datum.simple ↔ matchRoot i ∈ h.datum.simple
  ambient : (m₁).datum.I → M.I
  row : (m₁).datum.I → DiagramRootCase
  barredIndex : (m₁).datum.I → R.group.datum.I
  indivisible : ∀ i, ¬ ∃ β, ∀ y, M.datum.root' (ambient i) (R.inclusion s C y) =
    2 * M.datum.root' β (R.inclusion s C y)
  first : ∀ i x, (m₁).datum.datum.root' i (C.projection x) =
    ((row i).secondRootFactor * (row i).normFactor) • diagramRootSum (D := M) C.θ
      (Function.minimalPeriod C.θ.indexEquiv (ambient i)) (ambient i) x
  firstCoroot : ∀ i, (m₁).datum.datum.coroot i =
    (row i).firstCorootFactor • C.projection (M.datum.coroot (ambient i))
  barred : ∀ i y, R.group.datum.datum.root' (barredIndex i) y =
    (row i).secondRootFactor • M.datum.root' (ambient i) (R.inclusion s C y)
  second : ∀ i y, h.datum.datum.root' (matchRoot i) y =
    R.group.datum.datum.root' (barredIndex i) (ident y).val
  secondCoroot : ∀ i, R.inclusion s C (ident (h.datum.datum.coroot (matchRoot i))).val =
    ((row i).firstCorootFactor * (row i).normFactor) • diagramNorm (D := M) C.θ
      (Function.minimalPeriod C.θ.indexEquiv (ambient i)) (M.datum.coroot (ambient i))

namespace Comparison
variable {R s C} (L : R.Comparison s C)

def lower (Q : DiagramUnramified O ε) (s : (firstPin Q).rootDatum.Base) :
    DiagramDerivedCover.Based (sourcePinned Q s) :=
  Classical.choice (DiagramDerivedCover.nonempty_based _ Q.pair.redE)

def upper (R : V.Barred t) : DiagramDerivedCover.Based R.group :=
  Classical.choice (DiagramDerivedCover.nonempty_based _ V.target_quasiSplit.isConnectedReductive)

def endoscopic : DiagramDerivedCover.Based L.h :=
  Classical.choice (DiagramDerivedCover.nonempty_based L.h L.quasiSplit.isConnectedReductive)

def covers : R.Covers s where
  a := (lower Q s).source
  h := L.h
  b := L.endoscopic.source
  v₀ := (upper R).source
  first := (lower Q s).map
  second := L.endoscopic.map
  upper := (upper R).map
  based := (upper R).based
  ident := L.ident.trans (upper R).map.corootEquiv.symm
  action σ := by
    obtain ⟨w, hw⟩ := L.action σ
    refine ⟨w, fun y => ?_⟩
    simp only [LinearEquiv.trans_apply, DiagramDerivedCover.corootEquiv_symm]
    exact hw y

def rows : (L.covers.tori C).Rows where
  matchRoot := L.matchRoot
  based i := by
    let x := L.matchRoot ((lower Q s).map.index i)
    have he := L.endoscopic.based (L.endoscopic.map.index.symm x)
    rw [Equiv.apply_symm_apply] at he
    exact ((lower Q s).based i).trans ((L.based _).trans he.symm)
  ambient := L.ambient
  indivisible := L.indivisible
  row := L.row
  barredIndex := L.barredIndex
  first := L.first
  firstCoroot := L.firstCoroot
  barred := L.barred
  second i y := (L.second i y).trans (congrArg (R.group.datum.datum.root' (L.barredIndex i))
    ((upper R).map.corootEquiv_symm (L.ident y)).symm)
  secondCoroot i := (congrArg (R.inclusion s C)
    ((upper R).map.corootEquiv_symm (L.ident (L.h.datum.datum.coroot (L.matchRoot i))))).trans
      (L.secondCoroot i)

end Comparison
end DiagramOriginalDirection.Barred
end Langlands.Endoscopy.Weighted
