import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Langlands.Geometry.FormalGroup.CartierSeriesFaithful
import Langlands.Geometry.FormalGroup.CartierSeriesNorm
import Langlands.Geometry.FormalGroup.CartierSeriesWittSumsProof
import Langlands.Geometry.FormalGroup.CartierComparisonEvaluations
import Langlands.Geometry.FormalGroup.CartierNormRoots

/-! # The injective comparison from affine reconstruction -/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
noncomputable section

open AlgebraicGeometry CategoryTheory WithConv
universe u
namespace Langlands.DieudonneCovectors.CartierDual
open GroupScheme.AffineCoordinates CartierSeries WittCovector
attribute [local instance] coordinateCharP coordCocomm coordFinite

variable (p : ℕ) [Fact p.Prime] (k : Type u) [Field k] [CharP k p] [PerfectRing k p]
local notation "PG" => FinitePGroupScheme p k
local notation "A[" T "]" => hopfAlgebra (CommGroupScheme.toGrp (FinitePGroupScheme.G T))
local notation "F[" T "]" => DieudonneCovectors.frobenius p k A[T]
local notation "V[" T "]" => DieudonneCovectors.verschiebung p k A[T]
local notation "FV[" T "]" => DieudonneCovectors.frobenius_verschiebung p k A[T]
local notation "VF[" T "]" => DieudonneCovectors.verschiebung_frobenius p k A[T]

private theorem torsion_bound (T : PG) (x : ofGroupScheme p k T.G) : ∃ n : ℕ, p^n • x = 0 := by
  obtain ⟨n, hn⟩ := T.killed
  have he := congrArg (pullbackHom p k (G := T.G) (H := T.G)) hn
  rw [map_nsmul, map_zero, pullbackHom_apply, pullbackCovector_id] at he
  exact ⟨n, DFunLike.congr_fun he x⟩

/-- The diagonal expansion evaluated on the primitive covectors of each group. -/
def seriesEvaluations : ComparisonEvaluations p k where
  g T := seriesEval F[T] V[T] FV[T] VF[T] (wittSums p k) (torsion_bound p k T)
  frobenius T := seriesEval_F F[T] V[T] FV[T] VF[T] (wittSums p k) (torsion_bound p k T)
  verschiebung T := seriesEval_V F[T] V[T] FV[T] VF[T] (wittSums p k) (torsion_bound p k T)
  normalized T := seriesEval_normalized F[T] V[T] FV[T] VF[T] (wittSums p k) (torsion_bound p k T)
  detect T := seriesEval_detect F[T] V[T] FV[T] VF[T] (wittSums p k) (torsion_bound p k T)
  add T := seriesEval_add F[T] V[T] FV[T] VF[T] (wittSums p k) (torsion_bound p k T)
  scale T u c := by
    obtain ⟨r, rfl, hr⟩ := roots_exist p k c
    exact ⟨r, rfl, hr, fun x => seriesEval_scale F[T] V[T] FV[T] VF[T]
      (wittSums p k) (torsion_bound p k T) u x r hr⟩
  dualF T := seriesEval_dualF F[T] V[T] FV[T] VF[T] (wittSums p k) (torsion_bound p k T)
  dualV T := seriesEval_dualV F[T] V[T] FV[T] VF[T] (wittSums p k) (torsion_bound p k T)
  natural T U f := seriesEval_comp F[T] V[T] FV[T] VF[T] (wittSums p k) (torsion_bound p k T)
    F[U] V[U] FV[U] VF[U] (torsion_bound p k U) (pullbackCovector p k f)
    (pullbackCovector_frobenius p k f) (pullbackCovector_verschiebung p k f)


theorem seriesComparison (h : PrimitiveAffinePointReconstructionStatement p k) :
    HasInjectiveComparison p k := by
  let K := AlgebraicClosure k
  let : Algebra k (C p K) := ((algebraMap K (C p K)).comp (algebraMap k K)).toAlgebra
  let : IsScalarTower k K (C p K) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  refine ((seriesEvaluations p k).points K h ?_).hasInjectiveComparison
  intro T u a ha q hq hqp hallowed hne
  obtain ⟨d, hd, r, hr, hfix, hz⟩ := exists_norm_roots p k K q hq hqp hallowed hne
  let f := fun t => weightedExtension (extendSeries p k K) (r t) (hr t)
  let v : Fin d → WithConv (A[T] →ₐ[k] C p K) := fun t => toConv ((f t).comp a)
  refine ⟨d, hd, v, ?_, fun t => ⟨(Weight.ofRoots p (r t) (hr t)).val,
    (Weight.ofRoots p (r t) (hr t)).zero, hfix t, fun z l =>
      weightedExtension_coeff _ (coeff_extendSeries p k K) _ _ (a z) l⟩⟩
  apply WithConv.ext
  let b := (1 : WithConv (A[T] →ₐ[k] C p K)).ofConv
  refine (h T _ (pointEvaluation p k T b) (pointEvaluation_frobenius p k T b)
    (pointEvaluation_verschiebung p k T b)).unique ?_ (fun _ => rfl)
  intro x
  have he : Full.map b x.val = 0 := map_one
    (DieudonneCovectors.evaluate x : WithConv (A[T] →ₐ[k] C p K) →* _)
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
  exact seriesEval_norm (extendSeries p k K) (coeff_extendSeries p k K) r hr hz
    F[T] V[T] FV[T] VF[T] (wittSums p k) (torsion_bound p k T) (wittSums p K) u x

end Langlands.DieudonneCovectors.CartierDual
