import Langlands.Endoscopy.GeometricTransfer.KLocalPatches
import Langlands.Endoscopy.GeometricTransfer.KParameterDescent
import Langlands.Endoscopy.GeometricTransfer.KStableWalls
import Langlands.Endoscopy.GeometricTransfer.KTraceParameters
import Langlands.Endoscopy.GeometricTransfer.KContinuousFamily

/-! # Elliptic descent from a finite-to-one closed parameter map and local charts -/

noncomputable section
open Set Filter Topology Langlands.GroupScheme
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000
namespace Langlands.Endoscopy.GeometricTransfer.KDiagram
open SimultaneousTransfer KOrbital RealCusp SourceRows.EllipticChart
open scoped RealStable SimultaneousTransfer.PointInstances Transfer.Archimedean

universe t
variable {K : MW.KSpace} {C : Data K} {Z : KDiagram C} {m : Z.diagram.Rows}
  (X : Coordinates.{0,0,0,t} Z.diagram m) {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
  (τ : SmoothInvariant C P)

/-- The space of centres includes singular limits. The coordinates are
required only on representatives tending to a given centre. -/
structure CentreSpace where
  T : Type t
  [top : TopologicalSpace T]
  pos : (Σ a, X.I a) → T
  value : T → P
  agrees : ∀ i, value (pos i) = τ.index (X.orbit (X.rep i))
  closed : IsClosedMap value
  finite : ∀ u, (value ⁻¹' {u}).Finite
  patch : T → X.Patch
  [dim : ∀ z, FiniteDimensional ℝ (patch z).E]
  symmetry : ∀ z, (patch z).Symmetry
  coord : ∀ z, (Σ a, X.I a) → (patch z).E
  tends : ∀ z, Tendsto (coord z) (comap pos (𝓝 z)) (𝓝 0)
  hit : ∀ z, ∀ᶠ i in comap pos (𝓝 z), ∃ h : coord z i ∈ (patch z).R,
    (patch z).sign (coord z i) ≠ 0 ∧ X.loc ((patch z).point ⟨coord z i, h⟩) = i

namespace CentreSpace
attribute [local instance] top dim
variable {X τ} (B : CentreSpace X τ)

/-- Use the centres in the exact fibre even for representatives whose
parameter lies only near the given value. -/
def localPatches (u : P) : LocalPatches (τ := τ) (range B.patch) u where
  J := ↥(B.value ⁻¹' {u})
  finite := (B.finite u).fintype
  patch j := B.patch j.val
  mem j := mem_range_self _
  dim j := B.dim j.val
  symmetry j := B.symmetry j.val
  cover V hV := by
    let good (i : Σ a, X.I a) := ∃ j : ↥(B.value ⁻¹' {u}), ∃ x : (B.patch j.val).R,
      x.val ∈ V j ∧ (B.patch j.val).sign x.val ≠ 0 ∧ X.loc ((B.patch j.val).point x) = i
    have he : ∀ᶠ w in 𝓝 u, ∀ z ∈ B.value ⁻¹' {w}, ∀ i, B.pos i = z → good i := by
      apply B.closed.eventually_nhds_fiber
      intro z hz
      apply eventually_comap.mp
      filter_upwards [B.tends z (hV ⟨z, hz⟩), B.hit z] with i hi h
      obtain ⟨hx, hn, he⟩ := h
      exact ⟨⟨z, hz⟩, ⟨_, hx⟩, hi, hn, he⟩
    filter_upwards [he] with w hw i hi
    exact hw (B.pos i) ((B.agrees i).trans hi) i rfl

variable {D : Z.SourceRows} {Y : X.Tori} (A : D.EllipticChart X Y τ)

theorem germs (h : ∀ z, (B.localPatches (B.value z)).Lifts A) : A.Germs (range B.patch) := by
  apply germs_of_patches
  have hs : (range fun i => τ.index (X.orbit (X.rep i))) ⊆ range B.value := by
    rintro _ ⟨i, rfl⟩
    exact ⟨_, B.agrees i⟩
  intro u hu
  obtain ⟨z, rfl⟩ := closure_minimal hs B.closed.isClosed_range hu
  exact ⟨_, h z⟩

end CentreSpace

attribute [local instance] indexFintype
variable {R : ∀ e i, (C i).Rows (Z.upper e).E}
  (X : Coordinates.{0,0,0,0} Z.diagram (Z.rows R))

/-- Geometric, analytic and row data for the real elliptic inverse. -/
structure TraceAtlas where
  D : Z.SourceRows
  A : D.EllipticChart X (parameterTori X (traceInvariant C)) (traceInvariant C)
  centres : CentreSpace X (traceInvariant C)
  lifts : ∀ z, (centres.localPatches (centres.value z)).Lifts A
  sectors : ∀ z k, StableSectors (centres.patch z) k
  reductive : ∀ e, IsConnectedReductive (Z.upper e).H
  outer : ∀ e, FiniteGeometricOuterOrder (Z.upper e).θ
  presents : ∀ a j, Z.Presents R (X.row a j)
    (fun i => X.orbit (X.rep ⟨a, i⟩)) (X.matrix a) j
  closed : ClosedZeros C
  dense : DenseColumns C (D.visible X)
  stableClosed : ∀ e, (Z.upper e).ClosedZeros
  stableDense : ∀ e, Dense {q | CuspRow X e q}

namespace TraceAtlas
variable {X} (H : TraceAtlas X)

theorem descent : X.Descent (parameterTori X (traceInvariant C)) (range H.centres.patch) := by
  apply parameterDescent (trace_rowParameters R H.reductive H.outer) H.presents
    (H.centres.germs H.A H.lifts) _ H.closed H.dense H.stableClosed H.stableDense
  rintro y hy _ ⟨z, rfl⟩
  exact StableSectors.regular (H.sectors z) hy

include H in
theorem rows : X.Rows := Z.rows_of_presents R X H.presents

variable {G : Layers Z.diagram} (A : Z.ParabolicRows G R)
  {L : ∀ e, I C →L[ℂ] (Z.upper e).SI} (ht : ∀ e, (Z.rows R e).IsTransfer (L e).toLinearMap)

include H ht in
theorem recover (x : Z.measuredCuspidal) (p : X.P) :
    X.inverse (Z.ellipticCoord (Z.measuredTests L x.val)) p =
      (KOrbital.invariant C).tests.eval (X.orbit p) (testCoord C (I C) x.val) := by
  have hx : testCoord C (I C) x.val ∈ Z.diagram.cuspidal := x.property
  have h : Z.diagram.Transfers (Z.rows R) (Z.tests L).toLinearMap := fun e => ht e
  rw [Z.measured_coord, H.descent.sourceTransport _ hx p]
  unfold Coordinates.inverse Coordinates.recover
  erw [Coordinates.forward H.rows h hx]
  exact congrArg (fun v => (X.weight p : ℂ) * v (X.loc p).2)
    ((X.matrix (X.loc p).1).equiv.symm_apply_apply (X.column _ _))

include H ht A in
/-- Invert the measured cuspidal transfer without a filtration hypothesis. -/
theorem unique_lift (y : Z.MeasuredElliptic) (hy : y ∈ Z.measuredCuspidalTarget) :
    ∃! x : Z.measuredCuspidal, Z.measuredTests L x.val = y := by
  have h : Z.diagram.Transfers (Z.rows R) (Z.tests L).toLinearMap := fun e => ht e
  have hc (x : I C) (hx : x ∈ Z.diagram.cuspidal) : Z.tests L x ∈ Z.diagram.cuspidalTarget := by
    have hx' : (testCoord C (I C)).symm x ∈ Z.measuredCuspidal := by
      rw [Z.mem_measuredCuspidal, LinearEquiv.apply_symm_apply]
      exact (Z.mem_cuspidal x).mp hx
    have hm := A.measured_cusp ht (Submodule.mem_map.mpr ⟨_, hx', rfl⟩)
    change Z.ellipticCoord (Z.measuredTests L _) ∈ Z.diagram.cuspidalTarget at hm
    rwa [Z.measured_coord, LinearEquiv.apply_symm_apply] at hm
  obtain ⟨v, hv, he⟩ := Coordinates.lift H.descent H.rows h hc
    (show Z.ellipticCoord y ∈ Z.diagram.cuspidalTarget from hy)
  obtain ⟨x, rfl⟩ := (testCoord C (I C)).surjective v
  refine ⟨⟨x, hv⟩, Z.ellipticCoord.injective ((Z.measured_coord L x).trans he), ?_⟩
  intro z hz
  apply Subtype.ext
  apply (testCoord C (I C)).injective
  apply sub_eq_zero.mp
  apply Coordinates.detect H.descent H.rows h _ (Z.diagram.cuspidal.sub_mem z.property hv)
  rw [map_sub, he, sub_eq_zero]
  exact (Z.measured_coord L z.val).symm.trans (congrArg Z.ellipticCoord hz)

end TraceAtlas
end Langlands.Endoscopy.GeometricTransfer.KDiagram
