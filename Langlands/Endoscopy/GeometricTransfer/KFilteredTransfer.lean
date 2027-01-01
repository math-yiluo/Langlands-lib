import Langlands.Endoscopy.GeometricTransfer.KSourceGrading
import Langlands.Endoscopy.GeometricTransfer.KLeviDescent

/-! # Real simultaneous transfer from local comparison and inversion -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 2000000
set_option synthInstance.maxHeartbeats 160000
namespace Langlands.Endoscopy.GeometricTransfer.KDiagram
open SimultaneousTransfer KOrbital RealCusp
open scoped RealStable

universe t u
variable {K : MW.KSpace} {C : Data K} {Z : KDiagram C} {G : Layers Z.diagram}
  {R : ∀ e i, (C i).Rows (Z.upper e).E} {A : Z.ParabolicRows G R}
  {D : Z.SourceRows} {p : Z.Proper}

namespace ParabolicRows

/-- Data on the full elliptic diagram of a representative Levi. The comparison
of source columns and the boundary rows refer to the same Weyl action. -/
structure LeviModel.Inversion (N : A.LeviModel p) (D : Z.SourceRows) where
  source : N.SourceComparison D
  boundary : N.W.BoundaryRows
  L : ∀ e, I (Z.components p) →L[ℂ] (N.M.upper e).SI
  matching : ∀ e, (N.M.rows N.S e).IsTransfer (L e).toLinearMap
  X : Coordinates.{0,0,0,t} N.M.diagram (N.M.rows N.S)
  B : X.Tori
  patches : Set X.Patch
  descent : X.Descent B patches
  presents : ∀ a j, N.M.Presents N.S (X.row a j)
    (fun i => X.orbit (X.rep ⟨a, i⟩)) (X.matrix a) j

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [FiniteDimensional ℝ P]
  {τ : SmoothInvariant C P} (A : Z.ParabolicRows G R)
  (models : ∀ p ∈ G.reps, ∃ N : A.LeviModel p, Nonempty (N.Inversion.{t} D))
  (cover : D.Covers G) (hf : G.reps.Finite) (lifts : D.Germs G τ)

include models cover hf lifts in
/-- Derive all four graded conditions, using the full Levi cuspidal inverse
for both detection and lifting on the representative pair family. -/
theorem grading : G.SourceGrading ∧ G.TargetLeading ∧ G.ProperDetection ∧ G.ProperLifting := by
  refine ⟨A.sourceGrading ?_ cover hf lifts, A.targetLeading ?_, ?_, ?_⟩
  · intro p hp
    obtain ⟨N, ⟨J⟩⟩ := models p hp
    exact ⟨N, J.source⟩
  · intro p hp
    obtain ⟨N, ⟨J⟩⟩ := models p hp
    exact ⟨N, J.boundary⟩
  · intro p hp
    obtain ⟨N, ⟨J⟩⟩ := models p hp
    exact N.W.detect J.matching J.descent (N.M.rows_of_presents N.S J.X J.presents)
  · intro p hp
    obtain ⟨N, ⟨J⟩⟩ := models p hp
    exact N.W.lift J.matching N.D J.descent (N.M.rows_of_presents N.S J.X J.presents)

variable {L : ∀ e, I C →L[ℂ] (Z.upper e).SI}
  {X : Coordinates.{0,0,0,u} Z.diagram (Z.rows R)} {B : X.Tori} {patches : Set X.Patch}

include models cover hf lifts in
/-- The projected image and the measured cuspidal image from local data. -/
theorem image (ht : ∀ e, (Z.rows R e).IsTransfer (L e).toLinearMap) (cov : Z.diagram.Covered)
    (ha : X.Descent B patches)
    (hrep : ∀ a j, Z.Presents R (X.row a j) (fun i => X.orbit (X.rep ⟨a, i⟩)) (X.matrix a) j) :
    Function.Injective Z.diagram.projection ∧ Z.diagram.Image (Z.tests L).toLinearMap ∧
      Z.MeasuredImage L := by
  obtain ⟨hs, hl, hp, hq⟩ := A.grading models cover hf lifts
  exact image_of_descent ha (Z.rows_of_presents R X hrep) ht (A.comparison ht cov) cov hs hl hp hq

open Filter ArchOrbital.Chamber
open scoped _root_.Topology ArchOrbital.Chamber
attribute [local instance] KDiagram.finiteAut
variable {s : K.points} {O : Set K.points} {F : Z.Fibers s O} {H : F.Matching L}
  {ι : Type} [Finite ι] {charts : ι → (KOrbital.invariant C).Chamber}
  [∀ d, FiniteDimensional ℝ (charts d).E]
  {E : Type*} [AddCommGroup E] [Module ℂ E] [UniformSpace E] [T1Space E]
  {π : E →L[ℂ] I C} {κ : Type*} [Fintype κ] {k : κ → ℕ}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  {r : Column K → κ → V}

/-- With compatible fibers and a jet filtration, test the localized kernel
using a Levi that can vary with the sampled direction of the chamber atlas. -/
theorem decomposition [Fintype Z.E] (A : Z.ParabolicRows G H.rows)
    (models : ∀ p ∈ G.reps, ∃ N : A.LeviModel p, Nonempty (N.Inversion.{t} D))
    (cover : D.Covers G) (hf : G.reps.Finite) (lifts : D.Germs G τ)
    (cov : Z.diagram.Covered) (h : F.Compatible)
    {Y : Coordinates.{0,0,0,u} Z.diagram (Z.rows H.rows)} {T : Y.Tori} {U : Set Y.Patch}
    (ha : Y.Descent T U)
    (hrep : ∀ a j, Z.Presents H.rows (Y.row a j) (fun i => Y.orbit (Y.rep ⟨a, i⟩)) (Y.matrix a) j)
    (atlas : Atlas charts π r k) (param : (KOrbital.invariant C).SmoothParameter (KOrbital.locus O) r)
    (reduce : ∀ i : SampleIndex charts,
      (∀ᶠ z in 𝓝[>] (0 : ℝ), allowed C (((charts i.2.1).ray i.2.2.val).point z)) →
      H.Reduction G ((charts i.2.1).ray i.2.2.val))
    (fil : Z.diagram.JetFiltration F.extended F.irrelevant) :
    Z.MeasuredImage L ∧ F.Decomposition L H h := by
  obtain ⟨hs, hl, hp, hq⟩ := A.grading models cover hf lifts
  exact Fibers.Matching.decomposition_of_reduction h (A.comparison H.isTransfer cov) cov
    (atlas.stage param) param.cut (atlas.ray_over param) reduce ha hrep hs hl hp hq fil

end ParabolicRows
end Langlands.Endoscopy.GeometricTransfer.KDiagram
