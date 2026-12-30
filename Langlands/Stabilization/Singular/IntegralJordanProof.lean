import Langlands.Stabilization.Singular.IntegralJordan
import Langlands.Endoscopy.Weighted.Exponential.UnipotentOpen
import Langlands.Endoscopy.Weighted.LocalExponential.LocalRadius
import Langlands.Endoscopy.Weighted.TwistedJordanProof
import Langlands.GroupScheme.IntegralModel.CongruenceNeighborhoodBasisProof
import Langlands.GroupScheme.AffinePointTopologicalGroup
import Langlands.AlgebraicGeometry.PointTopology.RationalPointGroups

/-! # Integral Jordan parts and their geometric conjugates -/

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Stabilization.Singular
open GroupScheme GaloisPointComparison CharZeroLocalField KazhdanPatterson
  Langlands.AlgebraicGeometry.PointTopology LocalGalois LocalGalois.Separable Endoscopy.Weighted
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
universe u

open private ambient_exists from
  Langlands.Endoscopy.Weighted.TwistedJordanProof

/-- Continuous maps preserve the topological Jordan decomposition. -/
theorem map_topologicalJordan {G H : Type*} [Group G] [Group H]
    [TopologicalSpace G] [TopologicalSpace H] {p : ℕ} {g s u : G}
    (f : G →* H) (hf : Continuous f) (h : IsTopologicalJordanDecomposition p g s u) :
    IsTopologicalJordanDecomposition p (f g) (f s) (f u) := by
  obtain ⟨he, hc, ⟨m, hm, hpm, hsm⟩, hu⟩ := h
  refine ⟨by rw [he, map_mul], hc.map f, ⟨m, hm, hpm, by rw [← map_pow, hsm, map_one]⟩, ?_⟩
  simpa only [Function.comp_def, map_pow, map_one] using (hf.tendsto 1).comp hu

/-- The subgroup test for a conjugate uses closedness of the subgroup, with no
assumption that the conjugator normalizes it. -/
theorem conjugate_mem_iff_parts {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] {p : ℕ} {g s u : G}
    (h : IsTopologicalJordanDecomposition p g s u) (hp : 0 < p)
    (J : Subgroup G) (hJ : IsClosed (J : Set G)) (x : G) :
    x⁻¹ * g * x ∈ J ↔ x⁻¹ * s * x ∈ J ∧ x⁻¹ * u * x ∈ J := by
  let f := (MulAut.conj x⁻¹).toMonoidHom
  have e (y : G) : f y = x⁻¹ * y * x := by simp [f]
  have hf : Continuous f := by
    change Continuous (fun y => x⁻¹ * y * (x⁻¹)⁻¹)
    fun_prop
  simpa only [e] using (map_topologicalJordan f hf h).mem_subgroup_iff hp J hJ

set_option maxHeartbeats 800000 in
/-- Existence of the two integral parts by the openness of topological unipotence. -/
theorem integralJordan : IntegralJordanStatement.{u} := by
  intro F _ _ _ _ _ G _ _ M A r K g hg
  let : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
  let : TopologicalSpace A := sepClosureTopology F
  let : TopologicalSpace (G.affinePoints A) := G.affinePointsTopologicalSpace A
  let := localNormedField F
  let := localNormedField_ultrametric F
  let := localNormedField_complete F
  let := sepClosureNormedField F
  let := spectralNorm.normedAlgebra F (SeparableClosure F)
  have : IsTopologicalRing A := inferInstanceAs (IsTopologicalRing (SeparableClosure F))
  have : T2Space A := inferInstanceAs (T2Space (SeparableClosure F))
  have : T2Space (G.affinePoints A) := G.affinePointsT2Space A
  have : IsTopologicalGroup (G.affinePoints A) := G.affinePointsIsTopologicalGroup A
  have : IsTopologicalGroup (rationalPoints G) := rationalPoint_isTopologicalGroup F G
  have : T2Space (rationalPoints G) := rationalPoint_t2Space F G
  have hp := residueChar_prime F
  have ho := ToralDensity.isOpen_topUnipotent (LocalExp.residue_norm_lt_one F) G
  obtain ⟨hc, _, hopen, hb⟩ := LocalFieldIntegralModel.congruenceNeighborhoodBasis_proof F G M
  obtain ⟨n, hn⟩ := hb _ (ho.mem_nhds (show IsTopUnipotent (residueChar F) (1 : rationalPoints G)
    by simp [IsTopUnipotent]))
  let U : OpenSubgroup (rationalPoints G) := ⟨M.congruenceSubgroupAt n, (hopen n).2.1⟩
  have hcompact : Endoscopy.Weighted.IsCompactElement g := hc.closure_of_subset (Subgroup.zpowers_le.mpr hg)
  obtain ⟨s, u, h⟩ := ambient_exists hp U (fun _ hx => hn hx) hcompact
  obtain ⟨hs, hu⟩ := (h.mem_subgroup_iff hp.pos _ hc.isClosed).mp hg
  have hr : Continuous r := by
    let : TopologicalSpace (G.affinePoints (CommAlgCat.of F F)) := G.affinePointsTopologicalSpace _
    have hcoeff : Continuous (rationalCoeffEquiv F G) := by
      refine (rationalPointsAffineHomeomorph G).continuous.congr fun x => ?_
      apply Over.OverMorphism.ext
      rw [rationalPointsAffineHomeomorph_left, rationalCoeffEquiv_left]
    exact (GaloisPoint.isEmbedding_extend F (SeparableClosure F) G
      (algebraMap_isometry F (SeparableClosure F)).isEmbedding.isInducing).continuous.comp hcoeff
  have h' := map_topologicalJordan r hr h
  have hK : IsCompact (K : Set (G.affinePoints A)) := hc.image hr
  exact ⟨s, hs, u, hu, h, h', conjugate_mem_iff_parts h' hp.pos K hK.isClosed⟩

end Langlands.Stabilization.Singular
