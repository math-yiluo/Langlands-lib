import Langlands.Endoscopy.GeometricTransfer.KChamberCuspidal
import Langlands.Endoscopy.GeometricTransfer.JetLeviGrading

/-! # Global and local leading terms from nested real Levi restrictions -/

noncomputable section
open Set
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer
open ArchOrbital SimultaneousTransfer
open scoped RealStable RealStable.Classes
attribute [local instance] ArchOrbital.ProperRestrictions.top

namespace RealStable.Chambers.CuspCharts
variable {Y Y' : RealStable} {U : Set Y.points} {V : Set Y'.points}
  {P : Y.Chambers U} (B : P.CuspCharts) (k : B.R.J) (Q : Y'.Chambers V)
  {E : Type} [AddCommGroup E] [Module ℂ E] (a : E →ₗ[ℂ] Y.SI) (b : E →ₗ[ℂ] Y'.SI)

/-- The nested restriction factors through the other coordinate by a map
on regular rows carrying the prescribed lower parameters into its support. -/
def Through : Prop := ∃ M : Restriction Q.classes.parameter (B.R.q k),
  MapsTo M.up (B.lower k) Q.classes.values ∧ ∀ y, B.R.map k (a y) = M.map (b y)

variable {B k Q a b}

theorem Through.zero (h : B.Through k Q a b) (y : E) (hy : b y = 0) :
    B.R.map k (a y) = 0 := by
  obtain ⟨M, _, he⟩ := h
  rw [he, hy, map_zero]

theorem Through.germ (h : B.Through k Q a b) (y : E)
    (hy : Q.coefficients.model.loc (b y) = 0) :
    B.R.map k (a y) ∈ (B.R.lower k).germKernel (B.R.support B.lower k) := by
  obtain ⟨M, hm, he⟩ := h
  have hz : b y ∈ Y'.orbital.germKernel (Y'.locus V) := (Submodule.Quotient.mk_eq_zero _).mp hy
  rw [← Q.classes.parameter_locus] at hz
  rw [he]
  exact M.kernel (Set.toFinite _) (B.finite k) hm hz

end RealStable.Chambers.CuspCharts

namespace KDiagram.Chambers
variable {K : MW.KSpace} {C : KOrbital.Data K} {Z : KDiagram C} {s : K.points}
  (P : Z.Chambers s) (L : Layers Z.diagram)

/-- Occurrences, including two embeddings in one datum, are compared separately.
Every further restriction factors through an irrelevant coordinate or a strictly
higher degree of the same extended diagram. -/
structure LeviTower where
  charts : ∀ i, (P.stable i).CuspCharts
  cusp : ∀ i, L.stableCusp i = (charts i).R.cusp
  top : ∀ e, L.stableCusp (Z.top e) ≤ Z.diagram.stableCuspidal e
  action : ∀ i (g : Z.aut i), ∀ x ∈ L.stableCusp i, g.val x ∈ L.stableCusp i
  through : ∀ i (a : Z.diagram.Occurrence i) (k : (charts i).R.J),
    (∃ e r, (charts i).Through k (P.aux e r) (Z.diagram.atPair a)
      (Z.diagram.atIrrelevant e r)) ∨
    (∃ j, L.pairDegree i < L.pairDegree j ∧ ∃ b : Z.diagram.Occurrence j,
      (charts i).Through k (P.stable j) (Z.diagram.atPair a) (Z.diagram.atPair b))

namespace LeviTower
variable {P L} (B : P.LeviTower L)
attribute [local instance] KDiagram.finiteAut
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 150000

include B in
/-- The global leading term on each proper pair is cuspidal. -/
theorem targetLeading (cov : Z.diagram.Covered) : L.TargetLeading := by
  intro n y hy hn p i
  let x : Z.diagram.simultaneous := ⟨y, hy⟩
  obtain ⟨a⟩ := Z.diagram.occurrence_nonempty cov i.val
  rw [B.cusp]
  change x.val i.val ∈ (B.charts i.val).R.cusp
  rw [← Z.diagram.atPair_projection x a, ProperRestrictions.cusp, Submodule.mem_iInf]
  intro k
  rcases B.through i.val a k with ⟨e, r, h⟩ | ⟨j, hj, b, h⟩
  · exact h.zero _ (hy.2.2 e r)
  · apply h.zero
    rw [Z.diagram.atPair_projection]
    rw [L.pairDegree_proper i.property, p.property.2] at hj
    cases he : L.label j with
    | none =>
      rw [Layers.pairDegree, he] at hj
      exact (Nat.not_lt_zero _ hj).elim
    | some q =>
      rw [L.pairDegree_proper he] at hj
      exact hn q j he (Nat.lt_of_succ_lt_succ hj)

/-- The same factorizations descend to the local kernels. -/
def germs : L.CuspGerms P.fibers.extended P.fibers.irrelevant where
  lower i := (B.charts i).R.J
  tests i k := ((B.charts i).R.lower k).tests
  restrict i k := ((B.charts i).R.map k).toLinearMap
  null i k := ((B.charts i).R.lower k).germKernel ((B.charts i).R.support (B.charts i).lower k)
  cusp := B.cusp
  top := B.top
  action := B.action
  localized i := by rw [B.cusp]; exact (B.charts i).localized
  tower i a k := by
    rcases B.through i a k with ⟨e, r, h⟩ | ⟨j, hj, b, h⟩
    · exact Or.inl ⟨e, r, h.germ⟩
    · exact Or.inr ⟨j, hj, b, h.germ⟩

/-- The local filtration required by the induction kernel theorem. -/
def filtration (h : P.fibers.Compatible)
    {T : Z.diagram.source.Q →ₗ[ℂ] Z.diagram.Elliptic}
    {V : Z.diagram.source.Q →ₗ[ℂ] Z.diagram.Extended}
    (hs : L.SourceGrading) (hl : L.ProperLifting) (hc : L.Comparison T V) :
    Z.diagram.JetFiltration P.fibers.extended P.fibers.irrelevant :=
  B.germs.filtration (P.fibers.restrictions h) hs hl hc

open RealCusp
universe t
variable {R : ∀ e i, (C i).Rows (Z.upper e).E} (H : Z.RawMatches R)
  (A : P.fibers.ClassCharts R) (samples : P.OnSamples)
  {X : Coordinates.{0,0,0,t} Z.diagram (Z.rows R)}
  {T : X.Tori} {patches : Set X.Patch}
  {U : Z.diagram.source.Q →ₗ[ℂ] Z.diagram.Extended}

include B in
/-- The measured image and prescribed-support decomposition using the same
grading and only the sampled directions for regular inversion. -/
theorem decomposition [Fintype Z.E]
    (data : ∀ j, P.fibers.RayData R (P.source.direction j))
    (ha : X.Descent T patches)
    (hrep : ∀ a j, Z.Presents R (X.row a j) (fun i => X.orbit (X.rep ⟨a, i⟩)) (X.matrix a) j)
    (comp : L.Comparison (Z.tests H.transfer).toLinearMap U)
    (cov : Z.diagram.Covered) (hs : L.SourceGrading)
    (hp : L.ProperDetection) (hq : L.ProperLifting) :
    Z.MeasuredImage H.transfer ∧ P.fibers.Decomposition H.transfer (H.matching P.fibers A)
      (P.compatible_iff.mpr samples) := by
  obtain ⟨_, im, measured⟩ := KDiagram.image_of_descent ha (Z.rows_of_presents R X hrep)
    H.isTransfer comp cov hs (B.targetLeading cov) hp hq
  have h := P.compatible_iff.mpr samples
  let M := H.matching P.fibers A
  let fil := B.filtration h hs hq comp
  exact ⟨measured, P.fibers.transferGeom_surjective H.transfer M (P.injective H A data),
    (P.fibers.transferGeom_kernel H.transfer M h fil cov im.2.1).trans
      (P.fibers.inducedRelations_eq h).symm,
    P.fibers.exists_sum H.transfer M (P.directions H data),
    P.fibers.transferGeom_pairing H.transfer M⟩

end LeviTower
end KDiagram.Chambers
end Langlands.Endoscopy.GeometricTransfer
