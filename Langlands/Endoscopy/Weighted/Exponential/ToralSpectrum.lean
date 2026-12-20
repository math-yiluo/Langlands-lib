import Langlands.Endoscopy.Weighted.Exponential.ToralDensity
import Langlands.Endoscopy.Weighted.Exponential.UnipotentOpen
import Langlands.Endoscopy.Weighted.Exponential.SpectralClosure
import Langlands.GroupScheme.Rational.CompactMatrixIntegrality
import Mathlib.Topology.MetricSpace.Ultra.Basic

/-! # Extending the exponential disk bound from maximal tori -/

noncomputable section

universe u v
open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.ToralDensity

open GroupScheme Langlands.AlgebraicGeometry.PointTopology

variable {F : Type u} [NontriviallyNormedField F] [CompleteSpace F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {K : Type v} [NormedField K] [IsAlgClosed K] {p n : ℕ}

local instance : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X

/-- For a continuous family of matrices on the group, a closed condition on all
roots over an algebraically closed field can be tested on maximal tori within
the topologically unipotent locus. -/
theorem of_tori (hG : IsConnectedReductive G) (hp : ‖(p : F)‖ < 1)
    (M : rationalPoints G → Matrix (Fin n) (Fin n) K) (hM : Continuous M)
    {S : Set K} (hS : IsClosed S)
    (htori : ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (j : T.toGrp ⟶ G),
      IsMaximalTorus j → ∀ [IsAffine T.toGrp.X.left] (t : rationalPoints T.toGrp),
        IsTopUnipotent p t → ∀ z, (M (rationalPoints.map j t)).charpoly.IsRoot z → z ∈ S)
    (g : rationalPoints G) (hg : IsTopUnipotent p g) :
    ∀ z, (M g).charpoly.IsRoot z → z ∈ S := by
  let : IsAffineHom G.X.hom := hG.isAffineHom
  let : Smooth G.X.hom := hG.smooth
  let V : Set (rationalPoints G) := {x | ∀ z, (M x).charpoly.IsRoot z → z ∈ S}
  have hV : IsClosed V := (isClosed_spectrum hS).preimage hM
  by_contra h
  obtain ⟨T, j, hj, t, ht, hbad⟩ := exists_mem_torus hG _
    ((isOpen_topUnipotent hp G).inter hV.isOpen_compl) ⟨g, hg, h⟩
  let : IsClosedImmersion j.hom.hom.left := hj.2.1
  let : IsAffine T.toGrp.X.left := isAffine_of_isAffineHom j.hom.hom.left
  exact hbad (htori T j hj t (of_map j hj.2.1 p ht))

/-- A strict bound for the distance from one, in every rational maximal torus,
passes to all topologically unipotent points in the given representation. -/
theorem root_bound [NormedAlgebra F K] [IsUltrametricDist K]
    (hG : IsConnectedReductive G) (hp : ‖(p : F)‖ < 1)
    (ρ : MatrixRepresentation G (Fin n))
    (htori : ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (j : T.toGrp ⟶ G),
      IsMaximalTorus j → ∀ [IsAffine T.toGrp.X.left] (t : rationalPoints T.toGrp),
        IsTopUnipotent p t → ∀ z : K,
          (((ρ.rationalMatrix (rationalPoints.map j t)).val.map (algebraMap F K)).charpoly.IsRoot z) →
          ‖z - 1‖ ^ (p - 1) < ‖(p : F)‖)
    (g : rationalPoints G) (hg : IsTopUnipotent p g) :
    ∀ z : K, ((ρ.rationalMatrix g).val.map (algebraMap F K)).charpoly.IsRoot z →
      ‖z - 1‖ ^ (p - 1) < ‖(p : F)‖ := by
  let M := fun x : rationalPoints G => (ρ.rationalMatrix x).val.map (algebraMap F K)
  have hM : Continuous M := continuous_matrix fun i j =>
    (continuous_algebraMap F K).comp (ρ.continuous_rationalMatrix_entry i j)
  have hS : IsClosed {z : K | ‖z - 1‖ ^ (p - 1) < ‖(p : F)‖} := by
    have hc : Continuous (fun z : K => (z - 1) ^ (p - 1)) := by fun_prop
    simpa only [Metric.ball, dist_zero_right, norm_pow, Set.preimage_ofPred_eq] using
      (IsUltrametricDist.isClosed_ball (0 : K) ‖(p : F)‖).preimage hc
  exact of_tori hG hp M hM hS htori g hg

end Langlands.Endoscopy.Weighted.ToralDensity
