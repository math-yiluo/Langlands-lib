import Langlands.Endoscopy.Weighted.DiagramPinnedReflections
import Langlands.Endoscopy.Weighted.DiagramScaledRoots

/-! # Choosing the first base and matching the barred endoscopic subsystem -/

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
open GroupScheme.BasedBorelExponent DiagramCentersProof

/-- The image of the sum of the positive coroots selects a base on the first side. -/
theorem DiagramScaledRoots.exists_base {M H : BasedDatum.{0,0,0}} (S : DiagramScaledRoots M H) :
    ∃ b : M.datum.Base, ∀ i ∈ b.support, H.base.IsPos (S.q i) := by
  let := Fintype.ofFinite H.I
  let y := positiveCorootSum H.datum H.base
  obtain ⟨b, hb⟩ := Langlands.LinearAlgebra.exists_base_coroot_nonneg M.datum.flip
    (M.datum.flip.toLinearMap (S.f y))
  refine ⟨b.flip, fun i hi => ?_⟩
  have h : 0 ≤ M.datum.root' i (S.f y) := hb i hi
  have hp : 0 < (S.m i : ℤ) := by exact_mod_cast S.pos i
  rw [S.root, nsmul_eq_mul, mul_nonneg_iff_of_pos_left hp] at h
  change 0 ≤ H.datum.toLinearMap (H.datum.root (S.q i)) (positiveCorootSum H.datum H.base) at h
  rw [pairing_root_positiveCorootSum, mul_nonneg_iff_of_pos_left (by decide : (0 : ℤ) < 2)] at h
  exact H.base.isPos_iff'.mpr h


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
  (R : V.Barred t) (E : DiagramOriginalPinning T)

private abbrev initial (Q : DiagramUnramified O ε) := (firstPin Q).base
local notation "C₁" => E.refCoords Q (initial Q)
local notation "M₁" => DiagramPinned.datum (sourcePinned Q (initial Q))

/-- The first centralizer roots expressed in the original root system,
with their restricted roots in the barred centralizer. -/
structure RestrictedRoots where
  ambient : (M₁).I → E.datum.I
  row : (M₁).I → DiagramRootCase
  barredIndex : (M₁).I → R.group.datum.I
  indivisible : ∀ i, ¬ ∃ β, ∀ y, E.datum.datum.root' (ambient i) (R.inclusion (initial Q) (C₁) y) =
    2 * E.datum.datum.root' β (R.inclusion (initial Q) (C₁) y)
  first : ∀ i x, (M₁).datum.root' i ((C₁).projection x) =
    ((row i).secondRootFactor * (row i).normFactor) • diagramRootSum (D := E.datum) E.θ
      (Function.minimalPeriod E.θ.indexEquiv (ambient i)) (ambient i) x
  firstCoroot : ∀ i, (M₁).datum.coroot i =
    (row i).firstCorootFactor • (C₁).projection (E.datum.datum.coroot (ambient i))
  barred : ∀ i y, R.group.datum.datum.root' (barredIndex i) y =
    (row i).secondRootFactor • E.datum.datum.root' (ambient i) (R.inclusion (initial Q) (C₁) y)

/-- A quasi-split endoscopic group with the prescribed barred root subsystem.
Only the set of indices in that subsystem is specified. -/
structure Subsystem extends R.RestrictedRoots E where
  h : DiagramPinned F Ω
  quasiSplit : IsQuasiSplit h.group
  ident : h.datum.Y ≃ₗ[ℤ] corootLattice R.group.datum
  action : ∀ σ : Ω ≃ₐ[F] Ω, ∃ w : h.datum.datum.weylGroup, ∀ y,
    R.comparison.e.coweightEquiv
      (ident ((w.val * (pinningStar h.pin σ).val).coweightEquiv.symm y)).val =
      cocharacterLattice.galoisRepresentation F Ω Q.torus.W σ
        (R.comparison.e.coweightEquiv (ident y).val)
  embed : h.datum.I → R.group.datum.I
  image : Set.range embed = Set.range barredIndex
  root : ∀ k y, h.datum.datum.root' k y = R.group.datum.datum.root' (embed k) (ident y).val
  coroot : ∀ k, (ident (h.datum.datum.coroot k)).val = R.group.datum.datum.coroot (embed k)

namespace Subsystem
variable {R E} (S : R.Subsystem E)

theorem injective : Function.Injective S.embed := by
  intro i k he
  apply S.h.datum.datum.coroot.injective
  apply S.ident.injective
  apply Subtype.ext
  rw [S.coroot, S.coroot, he]

private theorem mem (i : (M₁).I) : S.barredIndex i ∈ Set.range S.embed := by
  rw [S.image]
  exact ⟨i, rfl⟩

def index (i : (M₁).I) : S.h.datum.I := (S.mem i).choose

theorem embed_index (i : (M₁).I) : S.embed (S.index i) = S.barredIndex i :=
  (S.mem i).choose_spec

theorem onto : Function.Surjective S.index := by
  intro k
  have h : S.embed k ∈ Set.range S.barredIndex := by rw [← S.image]; exact ⟨k, rfl⟩
  obtain ⟨i, hi⟩ := h
  exact ⟨i, S.injective ((S.embed_index i).trans hi)⟩

theorem second (i : (M₁).I) (y : S.h.datum.Y) :
    S.h.datum.datum.root' (S.index i) y = R.group.datum.datum.root' (S.barredIndex i) (S.ident y).val := by
  rw [S.root, S.embed_index]

def period (i : (M₁).I) := Function.minimalPeriod E.θ.indexEquiv (S.ambient i)

theorem secondCoroot (i : (M₁).I) :
    R.inclusion (initial Q) (C₁) (S.ident (S.h.datum.datum.coroot (S.index i))).val =
      ((S.row i).firstCorootFactor * (S.row i).normFactor) • diagramNorm (D := E.datum) E.θ
        (S.period i) (E.datum.datum.coroot (S.ambient i)) := by
  rw [S.coroot, S.embed_index]
  exact R.folded E (initial Q) i _ _ _ (S.indivisible i) (S.first i) (S.firstCoroot i) (S.barred i)

/-- The integral map from the barred endoscopic lattice to that of the first centralizer. -/
def lattice : S.h.datum.Y →ₗ[ℤ] (M₁).Y :=
  (C₁).projection.toIntLinearMap.comp ((R.inclusion (initial Q) (C₁)).comp
    ((corootLattice R.group.datum).subtype.comp S.ident.toLinearMap))

def scaled : DiagramScaledRoots (M₁) S.h.datum where
  f := S.lattice
  q := S.index
  onto := S.onto
  m i := S.period i * (S.row i).normFactor
  pos i := Nat.mul_pos (Function.minimalPeriod_pos_of_mem_periodicPts
    (E.θ.indexEquiv.injective.mem_periodicPts (S.ambient i))) (by cases S.row i <;> decide)
  root i y := by
    let z := (S.ident y).val
    have hf : diagramTwist (D := E.datum) E.θ (R.inclusion (initial Q) (C₁) z) =
        R.inclusion (initial Q) (C₁) z := ((R.fixedLattice E (initial Q)).fixed _).mp ⟨z, rfl⟩
    change (M₁).datum.root' i ((C₁).projection (R.inclusion (initial Q) (C₁) z)) = _
    rw [S.first, S.second, S.barred, diagramRootSum]
    simp only [twist_pow_fixed hf, Finset.sum_const, Finset.card_range, ← mul_smul]
    rw [mul_comm _ (Function.minimalPeriod _ _), mul_assoc, mul_comm (S.row i).secondRootFactor]
    rfl
  coroot i := by
    change (C₁).projection (R.inclusion (initial Q) (C₁) (S.ident (S.h.datum.datum.coroot (S.index i))).val) = _
    have hq : DiagramTorusQuotient E.datum (M₁) E.θ (R.fixedLattice E (initial Q)).n (C₁).projection :=
      (R.fixedLattice E (initial Q)).quotient
    rw [S.secondCoroot, map_nsmul, pi_diagramNorm hq, S.firstCoroot, ← mul_smul, ← mul_smul]
    congr 1
    ac_rfl

/-- Select a base of the first root datum adapted to the barred endoscopic pinning. -/
def base : (firstPin Q).rootDatum.Base := S.scaled.exists_base.choose

def comparison : R.Comparison S.base (E.refCoords Q S.base) where
  h := S.h
  quasiSplit := S.quasiSplit
  ident := S.ident
  action := S.action
  matchRoot := S.scaled.equiv
  based := by
    let L : DiagramScaledRoots (sourcePinned Q S.base).datum S.h.datum :=
      ⟨S.lattice, S.index, S.onto, S.scaled.m, S.scaled.pos, S.scaled.root, S.scaled.coroot⟩
    exact L.based S.scaled.exists_base.choose_spec
  ambient := S.ambient
  row := S.row
  barredIndex := S.barredIndex
  indivisible := S.indivisible
  first := S.first
  firstCoroot := S.firstCoroot
  barred := S.barred
  second := S.second
  secondCoroot := S.secondCoroot

end Subsystem
end DiagramOriginalDirection.Barred

open DiagramOriginalDirection
universe a b d e
namespace Unramified.PinnedLevi.GeometricTarget
open CharZeroLocalField LocalGalois LocalGalois.Separable
  Langlands.AlgebraicGeometry.PointTopology Langlands.Geometry.Building TwistedConjugacy
open CentralizerArrangement.CoverCells.Heights.Measures
open DiagramUnramifiedCharts DiagramReferenceCoordinates DiagramUnramifiedAlignment
attribute [local instance] diagramTopology affineGroup PinnedField.topology
  affineSource affineTarget DiagramUnramifiedCharts.affineEndo affineFixed

variable {P : InducedRegular.{a,b,d,0,e,0} F} {V : TwistedUnit P.R.space}
  {E : TwistChart U V} {J : PinnedLevi T E} {L : PinnedField T} {C : Correction L}
  (W : GeometricTarget J C) (j : P.L.rows.regular)
  {ε : D.H.affinePoints (CommAlgCat.of F (SeparableClosure F))}
  {Q : DiagramUnramified C.O ε} {z : Base J Q}

local notation "γ₀" => W.point (P.L.q j.val)

/-- The subsystem, the ambient chamber and the signed tests suffice at
this position. The first chamber is selected by the subsystem itself. -/
def comparisonOfSubsystem (z : Base J Q) (p : DiagramOriginalPinning T)
    {t : z.direction.secondPin.rootDatum.Base} {R : z.direction.Barred t}
    (S : R.Subsystem p)
    (ch : z.direction.IsAmbientChamber (p.refCoords Q (firstPin Q).base) t)
    (hr : p.Signed R.group.datum (R.inclusion (firstPin Q).base (p.refCoords Q (firstPin Q).base))
      Q.coordinate.ν γ₀) : W.RootComparison j z where
  original := p
  s := S.base
  t := t
  chamber := ch
  barred := R
  data := S.comparison
  signed := hr

end Unramified.PinnedLevi.GeometricTarget
end Langlands.Endoscopy.Weighted
