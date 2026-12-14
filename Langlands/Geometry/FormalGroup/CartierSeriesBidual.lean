import Langlands.Geometry.FormalGroup.CartierPointTranspose

/-! # Bidual symmetry of the series comparison on Verschiebung torsion -/

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open AlgebraicGeometry CategoryTheory WithConv
universe u
namespace Langlands.DieudonneCovectors.CartierDual
open GroupScheme.AffineCoordinates CartierSeries WittCovector CartierSeries.Diagonal
attribute [local instance] coordinateCharP coordCocomm coordFinite
open private torsion_bound from Langlands.Geometry.FormalGroup.CartierSeriesComparison
open private bidualCoordinates from Langlands.Geometry.FormalGroup.CartierPairingBidual
open private ComparisonEvaluations.spec from Langlands.Geometry.FormalGroup.CartierComparisonEvaluations
open private coeff_zero from Langlands.Geometry.FormalGroup.CartierCovectorDual

variable (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] [PerfectRing k p]
local notation "PG" => FinitePGroupScheme p k
local notation "A[" T "]" => hopfAlgebra (CommGroupScheme.toGrp (FinitePGroupScheme.G T))
local notation "F[" T "]" => DieudonneCovectors.frobenius p k A[T]
local notation "V[" T "]" => DieudonneCovectors.verschiebung p k A[T]
local notation "FV[" T "]" => DieudonneCovectors.frobenius_verschiebung p k A[T]
local notation "VF[" T "]" => DieudonneCovectors.verschiebung_frobenius p k A[T]
local notation "M[" T "]" => ofGroupScheme p k (FinitePGroupScheme.G T)
local notation "D[" T "]" => (M[T] →ₗ[WittVector p k] EventuallyZero p k k)

variable (h : PrimitiveAffinePointReconstructionStatement p k)

include h in
private theorem point_norm (T : PG) (u : D[T]) (a : A[T] →ₐ[k] C p k)
    (ha : ∀ x : M[T], Full.map a x.val = (seriesEvaluations p k).g T u x) :
    PointNormOne (toConv a) := by
  intro d r hr hz
  let f := fun t => scale (Weight.ofRoots p (r t) (hr t))
  let v : Fin d → WithConv (A[T] →ₐ[k] C p k) := fun t => toConv ((f t).comp a)
  apply WithConv.ext
  let b := (1 : WithConv (A[T] →ₐ[k] C p k)).ofConv
  refine (h T _ (pointEvaluation p k T b) (pointEvaluation_frobenius p k T b)
    (pointEvaluation_verschiebung p k T b)).unique ?_ (fun _ => rfl)
  intro x
  have he : Full.map b x.val = 0 := map_one
    (DieudonneCovectors.evaluate x : WithConv (A[T] →ₐ[k] C p k) →* _)
  rw [pointEvaluation_apply, he]
  have heval := congrArg Multiplicative.toAdd
    (map_prod (DieudonneCovectors.evaluate x) v Finset.univ)
  simp only [evaluate_toAdd, toAdd_prod] at heval
  rw [heval]
  have hv (t : Fin d) : Full.map (v t).ofConv x.val =
      Full.map (f t) ((seriesEvaluations p k).g T u x) := by
    change Full.map ((f t).comp a) x.val = _
    rw [Full.map_comp, LinearMap.comp_apply, ha]
  simp_rw [hv]
  exact seriesEval_norm (AlgHom.id k (C p k)) (fun _ _ => rfl) r hr hz
    F[T] V[T] FV[T] VF[T] (wittSums p k) (torsion_bound p k T) (wittSums p k) u x

variable [IsAlgClosed k]

/-- The explicit comparison points over the ground field itself. -/
def seriesPoints (h : PrimitiveAffinePointReconstructionStatement p k) : ComparisonPoints p k k := by
  refine (seriesEvaluations p k).points k h ?_
  intro T u a ha q hq hqp hallowed hne
  obtain ⟨d, hd, r, hr, hfix, hz⟩ := exists_norm_roots p k k q hq hqp hallowed hne
  refine ⟨d, hd, _, point_norm p k h T u a ha d r hr hz, fun t => ?_⟩
  exact ⟨(Weight.ofRoots p (r t) (hr t)).val, (Weight.ofRoots p (r t) (hr t)).zero,
    hfix t, fun z l => coeff_scale _ (a z) l⟩

local notation "P" => seriesPoints p k h

theorem seriesPoints_eval (T : PG) (u : D[T]) (x : M[T]) :
    Full.map ((P).point T u).ofConv x.val = (seriesEvaluations p k).g T u x :=
  ComparisonEvaluations.spec (seriesEvaluations p k) h T u x

theorem seriesPoints_norm (T : PG) (u : D[T]) : PointNormOne ((P).point T u) :=
  point_norm p k h T u _ (seriesPoints_eval p k h T u)

theorem seriesPoints_expands (T : PG) (u : D[T]) (x : M[T]) :
    Expands p (entry p k F[T] V[T] u x) (Full.map ((P).point T u).ofConv x.val) := by
  rw [seriesPoints_eval]
  exact seriesEval_expands F[T] V[T] FV[T] VF[T] (wittSums p k) (torsion_bound p k T) u x

omit [IsAlgClosed k] in
private theorem entry_square (T : PG) (u : D[T]) (x : M[T]) {n : ℕ}
    (hu : (dualV p k F[T])^[n] u = 0) (hx : (V[T])^[n] x = 0) :
    InSquare (entry p k F[T] V[T] u x) n := by
  intro i j hij
  unfold entry
  rcases hij with hi|hj
  · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hi
    rw [add_comm n, Function.iterate_add_apply, hu, Function.iterate_fixed (map_zero (dualV p k F[T])) l,
      LinearMap.zero_apply]
    exact coeff_zero p k 0
  · obtain ⟨l, rfl⟩ := Nat.exists_eq_add_of_le hj
    rw [add_comm n, Function.iterate_add_apply, hx, Function.iterate_fixed (map_zero V[T]) l,
      map_zero]
    exact coeff_zero p k 0

local notation "B[" T "]" => ComparisonPoints.comparison (seriesPoints p k h) T

theorem seriesComparison_V (T : PG) (u : D[T]) :
    B[T] (dualV p k F[T] u) = V[T.dual] (B[T] u) :=
  dualCovector_dilate T _ _ ((P).normalized T u) ((P).normalized T _) ((P).dualV T u)

omit [IsAlgClosed k] in
theorem primitiveBidual_V (T : PG) (x : M[T.dual.dual]) :
    primitiveBidual p k T (V[T.dual.dual] x) = V[T] (primitiveBidual p k T x) :=
  DieudonneCovectors.map_verschiebung p k (bidualCoordinates p k T) x

omit [IsAlgClosed k] in
theorem primitiveBidual_F (T : PG) (x : M[T.dual.dual]) :
    primitiveBidual p k T (F[T.dual.dual] x) = F[T] (primitiveBidual p k T x) :=
  DieudonneCovectors.map_frobenius p k (bidualCoordinates p k T) x

/-- The diagonal comparison is symmetric under primitive biduality when
both functionals are killed by an iterate of the dual Verschiebung. -/
theorem seriesComparison_bidual (T : PG) (u : D[T]) (v : D[T.dual]) {n : ℕ}
    (hu : (dualV p k F[T])^[n] u = 0) (hv : (dualV p k F[T.dual])^[n] v = 0) :
    u (primitiveBidual p k T (B[T.dual] v)) = v (B[T] u) := by
  have hu' : (V[T.dual])^[n] (B[T] u) = 0 := by
    have he : Function.Semiconj (B[T]) (dualV p k F[T]) V[T.dual] := seriesComparison_V p k h T
    rw [← he.iterate_right n u, hu, map_zero]
  have hv' : (V[T])^[n] (primitiveBidual p k T (B[T.dual] v)) = 0 := by
    have he : Function.Semiconj (B[T.dual]) (dualV p k F[T.dual]) V[T.dual.dual] :=
      seriesComparison_V p k h T.dual
    have he' : Function.Semiconj (primitiveBidual p k T) V[T.dual.dual] V[T] := primitiveBidual_V p k T
    rw [← he'.iterate_right n, ← he.iterate_right n v, hv, map_zero, map_zero]
  have ht := point_transpose T ((P).point T u) ((P).point T.dual v)
    ((P).normalized T u) ((P).normalized T.dual v) (seriesPoints_norm p k h T u)
    (entry_square p k T.dual v _ hv hu') (entry_square p k T u _ hu hv')
    (seriesPoints_expands p k h T.dual v _) (seriesPoints_expands p k h T u _)
  apply WittCovector.ext p k k
  intro i
  rw [← entry_self p k F[T] V[T] FV[T], ← entry_self p k F[T.dual] V[T.dual] FV[T.dual], ht]
  rfl

end Langlands.DieudonneCovectors.CartierDual
