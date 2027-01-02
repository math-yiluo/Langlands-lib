import Langlands.Endoscopy.GeometricTransfer.KTraceParameters
import Langlands.Endoscopy.GeometricTransfer.KSourceLifts

/-! # Restriction of trace parameters to twisted Levi charts -/

noncomputable section
open CategoryTheory AlgebraicGeometry Set Langlands.GroupScheme MeasureTheory
open scoped CategoryTheory.MonObj ContDiff Manifold Matrix.Norms.Operator Topology
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
namespace Langlands.Endoscopy.GeometricTransfer
open SimultaneousTransfer Transfer.Archimedean KDiagram KOrbital
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean
attribute [local instance] KOrbital.indexFintype

namespace TwistedTrace
open Langlands.AlgebraicGeometry.PointTopology
universe u
variable {F : Type u} [RCLike F] {G M : GroupScheme (Spec (CommRingCat.of F))}
  {α : G ≅ G} [IsAffine G.X.left] [IsAffine M.X.left] [LocallyOfFiniteType M.X.hom]
  (e : Embedding F) (W : Type u) [NormedAddCommGroup W] [NormedSpace ℝ W]
  [ChartedSpace W (rationalPoints M)] [LieGroup 𝓘(ℝ, W) ∞ (rationalPoints M)]
  (π : rationalPoints M →* rationalPoints G) (hπ : Continuous π) (z : rationalPoints G)

include hπ in
private theorem smooth_read_mul (P : Geometric α) :
    ContMDiff 𝓘(ℝ, W) 𝓘(ℝ, ℂ) ∞ (fun x => e.map (read P (π x * z))) := by
  let _ := rationalPoint_locallyCompactSpace F M
  let _ := FiniteDimensional.of_locallyCompact_manifold (rationalPoints M) 𝓘(ℝ, W)
  let A := Matrix (Fin P.dim) (Fin P.dim) ℂ
  let τ := (e.complexRep P).comp π
  let _ : MeasurableSpace (rationalPoints M) := borel _
  let _ : BorelSpace (rationalPoints M) := ⟨rfl⟩
  have ht : Continuous τ := Units.isOpenEmbedding_val.continuous_iff.mpr
    ((e.continuous_matrix P).comp hπ)
  have hτ := Langlands.LinearLieGroup.finiteDimensionalUnitHomSmooth W (rationalPoints M) A
    Measure.haar τ ht
  have hp : ContDiff ℝ ∞ (fun a : A => (a * (e.complexRep P z).val * P.op.map e.map).trace) :=
    (Matrix.traceLinearMap (Fin P.dim) ℝ ℂ).toContinuousLinearMap.contDiff.comp
      ((contDiff_id.mul contDiff_const).mul contDiff_const)
  simp_rw [e.complexRep_trace P, map_mul, Units.val_mul]
  exact hp.contMDiff.comp (Units.contMDiff_val.comp hτ)

include hπ in
/-- A right translate allows the origin of the twisted Levi chart to be arbitrary. -/
theorem Coordinates.smooth_mul (D : Coordinates α) :
    ContMDiff 𝓘(ℝ, W) 𝓘(ℝ, Fin D.size → ℂ) ∞ (fun x => D.complexValue e (π x * z)) :=
  contMDiff_pi_module_iff.mpr fun i => smooth_read_mul e W π hπ z (D.traces.test i)

end TwistedTrace

namespace KOrbital.Terms
variable {K J : MW.KSpace} {C : Data K} {B : Data J} (T : Terms C B)

/-- The ambient trace parameters read on each component of the Levi. -/
def leviTrace : SmoothInvariant B (TraceSpace K) where
  value p :=
    letI := (B p.1).affine
    letI := (B p.1).finiteType
    letI := (C (T.along p.1)).affine
    letI := (C (T.along p.1)).finiteType
    (traceInvariant C).value ⟨T.along p.1, (T.term p.1).A.P.j p.2⟩
  smooth j := by
    let _ := (B j).affine
    let _ := (B j).finiteType
    let _ := (B j).norm
    let _ := (B j).normedSpace
    let _ := (B j).charts
    let _ := (B j).lie
    let _ := (C (T.along j)).affine
    let _ := (C (T.along j)).finiteType
    let A := (T.term j).A
    have he : A.P.j = fun x => A.P.i x * A.L.z := funext fun x => by
      rw [A.origin, LeviEmbedding.point, A.points]
    change ContMDiff _ _ _ (fun x => (traceInvariant C).value ⟨T.along j, A.P.j x⟩)
    rw [he]
    exact (traceEntry_smooth (K := K) (T.along j)).contMDiff.comp
      ((traces K (T.along j)).smooth_mul (TwistedTrace.embedding ℝ) (B j).V A.P.i.toMonoidHom
        A.P.i.continuous A.L.z)
  constant j p g := by
    let _ := (B j).affine
    let _ := (B j).finiteType
    let _ := (C (T.along j)).affine
    let _ := (C (T.along j)).affineHom
    let _ := (C (T.along j)).finiteType
    let A := (T.term j).A
    have he : A.P.j ((rationalTwist (J.θ j)).conj g p.val) =
        (rationalTwist (K.θ (T.along j))).conj (A.P.i g) (A.P.j p.val) := by
      simp only [TwistedSpace.conj, A.P.right, A.P.left, map_inv]
    change (traceInvariant C).value ⟨T.along j, A.P.j ((rationalTwist (J.θ j)).conj g p.val)⟩ =
      (traceInvariant C).value ⟨T.along j, A.P.j p.val⟩
    rw [he]
    exact congrArg (traceEntry (K := K) (T.along j))
      ((traces K (T.along j)).complexValue_geometric (TwistedTrace.embedding ℝ)
        ((StableRepresentatives.geometricConjugate_iff _ _ _).mpr
          ⟨_, (StableRepresentatives.conj_ext _ _ _).symm⟩))

variable {T}

theorem Pairs.trace {x : Column K} {y : Column J} (h : T.Pairs x y) :
    (traceInvariant C).index x = T.leviTrace.index y := by
  obtain ⟨q, hq, rfl⟩ := h
  obtain ⟨he, -⟩ := hq
  exact congrArg (fun a => (traceInvariant C).value ⟨T.along y.1, a⟩) he.symm

end KOrbital.Terms

namespace KDiagram.SourceRows
variable {K : MW.KSpace} {C : Data K} {Z : KDiagram C} (D : Z.SourceRows) (G : Layers Z.diagram)

/-- Parameters of the common columns where the prescribed Levi datum is nonzero. -/
def supportValues (p : Z.Proper) (a : G.cusp p) : Set (TraceSpace K) :=
  {t | ∃ z : D.Pair p, (traceInvariant C).index z.val.1 = t ∧
    (KOrbital.invariant (Z.components p)).tests.eval z.val.2 a.val ≠ 0}

theorem compact_supportValues (p : Z.Proper) (a : G.cusp p) :
    IsCompact (closure (D.supportValues G p a)) := by
  obtain ⟨s, hs, hb⟩ := (D.T p).leviTrace.bound a.val
  refine IsCompact.of_isClosed_subset hs isClosed_closure (closure_minimal ?_ hs.isClosed)
  rintro _ ⟨z, rfl, hz⟩
  rw [z.property.trace]
  exact hb _ hz

/-- Only germs near the support of the degree being lifted are required. -/
def TraceLifts : Prop := ∀ p ∈ G.reps, ∀ a : G.cusp p,
  ∀ t ∈ closure (D.supportValues G p a), ∃ U ∈ 𝓝 t, ∃ x : I C,
    (∀ z : D.Pair p, (traceInvariant C).index z.val.1 ∈ U → (KOrbital.invariant C).tests.eval z.val.1 x =
      (KOrbital.invariant (Z.components p)).tests.eval z.val.2 a.val) ∧
    ∀ r ∈ off G p, ∀ z : D.Pair r, (traceInvariant C).index z.val.1 ∈ U →
      (KOrbital.invariant C).tests.eval z.val.1 x = 0

variable {D G}

theorem TraceLifts.germs (h : D.TraceLifts G) : D.Germs G (traceInvariant C) := by
  intro p hp
  refine ⟨⟨(D.T p).leviTrace, fun z => z.property.trace⟩, ?_⟩
  intro a t
  by_cases ht : t ∈ closure (D.supportValues G p a)
  · exact h p hp a t ht
  refine ⟨_, isClosed_closure.isOpen_compl.mem_nhds ht, 0, ?_, fun _ _ _ _ => map_zero _⟩
  intro z hz
  rw [map_zero]
  exact (not_ne_iff.mp fun hn => hz (subset_closure ⟨z, rfl, hn⟩)).symm

end KDiagram.SourceRows
end Langlands.Endoscopy.GeometricTransfer
