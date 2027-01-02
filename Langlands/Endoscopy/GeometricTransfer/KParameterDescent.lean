import Langlands.Endoscopy.GeometricTransfer.KStableBound
import Langlands.Endoscopy.GeometricTransfer.KSourceDescent
import Langlands.Endoscopy.GeometricTransfer.KCuspRows

/-! # Elliptic descent with compact control by finite blocks -/

noncomputable section
open Set
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
namespace Langlands.Endoscopy.GeometricTransfer.KDiagram
open SimultaneousTransfer RealCusp KOrbital
open scoped RealStable SimultaneousTransfer.PointInstances Transfer.Archimedean

universe t
variable {K : MW.KSpace} {C : Data K} {Z : KDiagram C}
  {R : ∀ e i, (C i).Rows (Z.upper e).E} {P : Type t} [NormedAddCommGroup P] [NormedSpace ℝ P]
  (X : Coordinates.{0,0,0,t} Z.diagram (Z.rows R)) (τ : SmoothInvariant C P)

/-- All the source parameters in one finite matrix, with zero adjoined to
allow an empty block. -/
def blockValues (a : X.Fibre) : Set P :=
  insert 0 (Set.range fun i : X.I a => τ.index (X.orbit (X.rep ⟨a, i⟩)))

private theorem exists_maximal (a : X.Fibre) : ∃ z ∈ blockValues X τ a,
    ∀ w ∈ blockValues X τ a, ‖w‖ ≤ ‖z‖ := by
  have hf : (blockValues X τ a).Finite := (Set.finite_range _).insert 0
  obtain ⟨z, hz, h⟩ := hf.isCompact.exists_isMaxOn (Set.insert_nonempty _ _) continuous_norm.continuousOn
  exact ⟨z, hz, fun _ hw => h hw⟩

/-- Use a single maximal parameter to control every representative in a block. -/
def blockControl (a : X.Fibre) : P := (exists_maximal X τ a).choose

variable [FiniteDimensional ℝ P]

/-- Support coordinates for the inversion criterion. The source remembers
its own representative, while a row controls every column of its matrix. -/
def parameterTori : X.Tori where
  X := P
  Y := P
  source p := τ.index (X.orbit (X.rep (X.loc p)))
  target a _ := blockControl X τ a
  proper s hs := by
    obtain ⟨r, hr⟩ := hs.isBounded.subset_closedBall 0
    refine ⟨_, isCompact_closedBall (0 : P) r, ?_⟩
    intro p _ hp
    have hb := hr hp
    rw [Metric.mem_closedBall, dist_zero_right] at hb ⊢
    exact le_trans ((exists_maximal X τ (X.loc p).1).choose_spec.2 _
      (Or.inr ⟨(X.loc p).2, rfl⟩)) hb

variable {X τ}

theorem RowParameters.stableBounded (H : RowParameters R τ)
    (hrep : ∀ a j, Z.Presents R (X.row a j) (fun i => X.orbit (X.rep ⟨a, i⟩)) (X.matrix a) j)
    (y : Z.diagram.Elliptic) : (parameterTori X τ).StableBounded y := by
  obtain ⟨s, hs, hv⟩ := H.bound y
  refine ⟨insert (0 : P) s, hs.insert 0, ?_⟩
  intro a j hn
  change blockControl X τ a ∈ insert 0 s
  have hm : blockControl X τ a ∈ blockValues X τ a := (exists_maximal X τ a).choose_spec.1
  rcases hm with h | ⟨i, hi⟩
  · exact Or.inl h
  · rw [← hi]
    exact Or.inr (hv (X.row a j) hn _ ((hrep a j).2.1 _ |>.mpr ⟨i, rfl⟩))

/-- The representative parameter already lies in the source parameter space. -/
def SourceRows.parameterChart (D : Z.SourceRows) (X : Coordinates.{0,0,0,t} Z.diagram (Z.rows R))
    (τ : SmoothInvariant C P) (off : Set (Column K))
    (dense : ∀ p, DenseColumns (Z.components p) (D.pull p off))
    (conjugate : ∀ p, Conjugate C (X.orbit (X.rep (X.loc p))) (X.orbit p) (X.weight p))
    (related : ∀ p, X.relate (X.rep (X.loc p)) p (X.weight p)) :
    D.EllipticChart X (parameterTori X τ) τ where
  off := off
  dense := dense
  parameter := id
  continuous := continuous_id
  agrees i := by
    change τ.index _ = τ.index (X.orbit (X.rep (X.loc (X.rep i))))
    rw [X.loc_rep]
  conjugate := conjugate
  related := related

variable {D : Z.SourceRows} {A : D.EllipticChart X (parameterTori X τ) τ}
  {patches : Set X.Patch}

/-- Elliptic descent from representative germs, stable regularity on the
patches, and dense systems of source and target evaluations. -/
theorem parameterDescent (H : RowParameters R τ)
    (hrep : ∀ a j, Z.Presents R (X.row a j) (fun i => X.orbit (X.rep ⟨a, i⟩)) (X.matrix a) j)
    (hg : A.Germs patches)
    (hreg : ∀ y ∈ Z.diagram.cuspidalTarget, ∀ d ∈ patches, d.StableRegular y)
    (hc : ClosedZeros C) (hd : DenseColumns C (D.visible X))
    (ht : ∀ e, (Z.upper e).ClosedZeros) (hv : ∀ e, Dense {q | CuspRow X e q}) :
    X.Descent (parameterTori X τ) patches where
  stableSupport y _ := H.stableBounded hrep y
  stableRegular := hreg
  source := hg.realize
  sourceDetect := sourceDetect hc hd
  sourceTransport x _ := sourceTransport A.conjugate x
  targetDetect := targetDetect ht hv

end Langlands.Endoscopy.GeometricTransfer.KDiagram
