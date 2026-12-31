import Langlands.Endoscopy.GeometricTransfer.ArchClassFiber
import Langlands.Endoscopy.GeometricTransfer.KContinuousTransfer
import Langlands.Endoscopy.GeometricTransfer.KLocal
import Langlands.Endoscopy.GeometricTransfer.KImage
import Langlands.Endoscopy.GeometricTransfer.KStableSupport

/-! # Common-row transfer at a prescribed real K-space class -/

noncomputable section
open CategoryTheory AlgebraicGeometry Set
open scoped CategoryTheory.MonObj ContDiff Manifold
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer
open Langlands.GroupScheme SimultaneousTransfer Transfer.Archimedean
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean RealStable

namespace KOrbital
variable {G H J : GroupScheme (Spec (CommRingCat.of ℝ))}
  {α : G ≅ G} {θ : H ≅ H} {φ : J ≅ J} {E : Auxiliary θ φ}
  [IsAffineHom H.X.hom] [IsAffine H.X.left] [IsAffine J.X.left]
  [LocallyOfFiniteType H.X.hom] [LocallyOfFiniteType J.X.hom]
  {S : StableData E} {W : Type} [NormedAddCommGroup W] [NormedSpace ℝ W]
  [ChartedSpace W (rationalPoints J)] [LieGroup 𝓘(ℝ, W) ∞ (rationalPoints J)]
  {k : ArchIntegrals.StableConverges S W} {T : ∀ p : Regular φ, StableRepresentatives φ p}

/-- A semisimple parameter chart for the norm used in the regular equations.
The source parameter can have an empty rational fiber on this component. -/
structure RowFiber [IsAffineHom G.X.hom] [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] (r : RowData α E)
    (V W : Type) [NormedAddCommGroup V] [NormedSpace ℝ V]
    [NormedAddCommGroup W] [NormedSpace ℝ W]
    [ChartedSpace V (rationalPoints G)] [ChartedSpace W (rationalPoints J)]
    (O : Set (rationalPoints G)) (U : Set (rationalPoints H)) where
  P : Type
  Q : Type
  [pn : NormedAddCommGroup P]
  [ps : NormedSpace ℝ P]
  [pf : FiniteDimensional ℝ P]
  [qn : NormedAddCommGroup Q]
  [qs : NormedSpace ℝ Q]
  [qf : FiniteDimensional ℝ Q]
  chart : ArchIntegrals.Parameters r.N E V W P Q
  fiber : chart.ClassFiber O U (MW.StableInChart θ)

namespace Component
variable (c : Component α) (r : c.Rows E) (O : Set (rationalPoints G)) (U : Set (rationalPoints H))

/-- The chart and class data with the component's own real manifold. -/
abbrev Fiber (W : Type) [NormedAddCommGroup W] [NormedSpace ℝ W]
    [ChartedSpace W (rationalPoints J)] :=
  letI := c.affine
  letI := c.affineHom
  letI := c.finiteType
  letI := c.norm
  letI := c.normedSpace
  letI := c.charts
  RowFiber r c.V W O U

/-- Matching on all the component rows and a class chart suffice for support. -/
def supportOfFiber (A : c.Fiber r O U W)
    (L : c.orbital.Q →L[ℂ] ArchIntegrals.SI S W k T)
    (ht : (matching S W k T c r).IsTransfer L.toLinearMap) (hd : Dense (c.regular r)) :
    c.supportData O U L := by
  letI := c.affine
  letI := c.affineHom
  letI := c.finiteType
  letI := c.norm
  letI := c.normedSpace
  letI := c.charts
  letI := c.lie
  letI := A.pn
  letI := A.ps
  letI := A.pf
  letI := A.qn
  letI := A.qs
  letI := A.qf
  exact { N := r.N, R := r.R, b := r.b, rows_match := ht, dense := hd,
          P := A.P, Q := A.Q, chart := A.chart, source := A.fiber.source,
          target := A.fiber.target, X := {A.fiber.value}, Y := A.chart.tgt '' U,
          finiteX := finite_singleton _, finiteY := A.fiber.finite_image, maps := A.fiber.maps,
          src_mem := A.fiber.source_mem, tgt_mem := A.fiber.target_mem }

end Component
end KOrbital

namespace KDiagram
variable {K : MW.KSpace} {C : KOrbital.Data K} (Z : KDiagram C)

/-- Regular matching hypotheses for the elliptic data on the K-space. -/
structure RawMatches (R : ∀ e i, (C i).Rows (Z.upper e).E) : Prop where
  roots : ∀ e i, KOrbital.Component.SameRoots (Z.upper e).T (C i) (R e i)
  raw : ∀ e i, KOrbital.Component.RawExists (Z.upper e).S (Z.upper e).W (C i) (R e i)
  continuous : ∀ e g, Continuous (fun p => ArchIntegrals.stable (Z.upper e).S (Z.upper e).W
    (Z.upper e).k (Z.upper e).T p g)
  dense : ∀ e, Dense (KOrbital.regular C (R e))

/-- The local diagram with source support defined by stable conjugacy (st1). -/
abbrev StableFibers (s : K.points) := Z.Fibers s (KOrbital.stableSemisimpleClass K s)

variable {Z} {s : K.points} {R : ∀ e i, (C i).Rows (Z.upper e).E}

/-- Charts describing the same prescribed target sets across the components. -/
abbrev Fibers.ClassCharts (F : Z.StableFibers s) (R : ∀ e i, (C i).Rows (Z.upper e).E) :=
  ∀ e i, (C i).Fiber (R e i) (KOrbital.part (KOrbital.stableSemisimpleClass K s) i)
    (F.U (Z.top e)) (Z.upper e).W

/-- In a component meeting the source class the chosen parameter cuts out
precisely (st1) with respect to any representative in that component. -/
theorem Fibers.source_iff (F : Z.StableFibers s) (A : F.ClassCharts R) (e : Z.E)
    (i : K.family.Index) {x z : (K.family.component i).points}
    (hx : x ∈ KOrbital.part (KOrbital.stableSemisimpleClass K s) i) (hz : K.Semisimple ⟨i, z⟩) :
    letI := (C i).affine
    letI := (C i).affineHom
    letI := (C i).finiteType
    letI := (C i).norm
    letI := (C i).normedSpace
    letI := (C i).charts
    letI := (A e i).pn
    letI := (A e i).ps
    letI := (A e i).qn
    letI := (A e i).qs
    MW.StableInChart (K.θ i) x z ↔ (A e i).chart.src z = (A e i).fiber.value := by
  let _ := (C i).affine
  let _ := (C i).affineHom
  let _ := (C i).finiteType
  let _ := (C i).norm
  let _ := (C i).normedSpace
  let _ := (C i).charts
  let _ := (A e i).pn
  let _ := (A e i).ps
  let _ := (A e i).qn
  let _ := (A e i).qs
  have h := (A e i).fiber.source_iff z
  have he := Set.ext_iff.mp (KOrbital.part_stableSemisimpleClass hx) z
  exact (and_iff_right hz).symm.trans (he.symm.trans (h.trans (and_iff_right hz)))

theorem Fibers.finite_classes (F : Z.StableFibers s) (A : F.ClassCharts R) (e : Z.E) :
    ∃ B ⊆ F.U (Z.top e), B.Finite ∧ ∀ t, t ∈ F.U (Z.top e) ↔
      TwistedSemisimple (Z.upper e).θ t ∧ ∃ r ∈ B, MW.StableInChart (Z.upper e).θ r t := by
  let _ := (C s.1).affine
  let _ := (C s.1).affineHom
  let _ := (C s.1).finiteType
  let _ := (C s.1).norm
  let _ := (C s.1).normedSpace
  let _ := (C s.1).charts
  let _ := (A e s.1).pn
  let _ := (A e s.1).ps
  let _ := (A e s.1).qn
  let _ := (A e s.1).qs
  exact (A e s.1).fiber.finite_classes

namespace RawMatches
variable (H : Z.RawMatches R)

/-- The continuous transfer on test quotients for each elliptic datum. -/
def transfer (e : Z.E) : KOrbital.I C →L[ℂ] (Z.upper e).SI :=
  KOrbital.continuousTransferOfRaw (Z.upper e).S (Z.upper e).W (Z.upper e).k (Z.upper e).T
    C (R e) (H.roots e) (H.raw e) (H.continuous e) (H.dense e)

theorem isTransfer (e : Z.E) : (Z.rows R e).IsTransfer (H.transfer e).toLinearMap :=
  KOrbital.continuousTransferOfRaw_isTransfer (Z.upper e).S (Z.upper e).W (Z.upper e).k (Z.upper e).T
    C (R e) (H.roots e) (H.raw e) (H.continuous e) (H.dense e)

variable (F : Z.StableFibers s) (A : F.ClassCharts R)

/-- The test maps just constructed satisfy the hypotheses for localization. -/
def matching : F.Matching H.transfer where
  continuous := H.continuous
  component e i := (C i).supportOfFiber (R e i) _ _ (A e i) _
    (KOrbital.continuousTransferOfRaw_inject (Z.upper e).S (Z.upper e).W (Z.upper e).k
      (Z.upper e).T C (R e) (H.roots e) (H.raw e) (H.continuous e) (H.dense e) i)
    (Dense.mono (s₁ := KOrbital.regular C (R e)) (fun _ h => h i) (H.dense e))

end RawMatches
end KDiagram
end Langlands.Endoscopy.GeometricTransfer
