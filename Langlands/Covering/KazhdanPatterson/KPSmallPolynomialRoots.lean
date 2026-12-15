import Langlands.Covering.KazhdanPatterson.KPInvariantSection
import Langlands.Covering.KazhdanPatterson.KPPolynomialPowerRoot
import Langlands.Covering.KazhdanPatterson.PowerNeighborhoods

/-! # Polynomial roots near the identity in a finite algebra -/

noncomputable section
namespace Langlands.KazhdanPatterson

open Set Filter _root_.Topology HarmonicAnalysis UnitConjugation
open _root_.Algebra _root_.Polynomial
open scoped NNReal
open private hasStrictFDerivAt_pow_one from Langlands.Covering.KazhdanPatterson.PowerNeighborhoods

private theorem small_mem_adjoin_pow {F R : Type} [NontriviallyNormedField F] [CompleteSpace F]
    [NormedRing R] [NormedAlgebra F R] [FiniteDimensional F R] [LocallyCompactSpace R]
    {n : ℕ} (hn : (n : F) ≠ 0) : ∀ᶠ x in 𝓝 (1 : R), x ∈ (adjoin F ({x ^ n} : Set R)) := by
  let f : R → R := fun x => x - (n : F)⁻¹ • (x ^ n)
  have hd : HasStrictFDerivAt f (0 : R →L[F] R) 1 := by
    have h := (hasStrictFDerivAt_id (𝕜 := F) (1 : R)).sub
      ((hasStrictFDerivAt_pow_one (F := F) (R := R) n).const_smul (n : F)⁻¹)
    rw [inv_smul_smul₀ hn,sub_self] at h
    exact h
  obtain ⟨S,hS,hl⟩ := hd.exists_lipschitzOnWith_of_nnnorm_lt (1/2) (by simp)
  obtain ⟨J,hJ,h1,hsub⟩ := exists_compact_subset isOpen_interior (mem_interior_iff_mem_nhds.mpr hS)
  obtain ⟨δ,hδ,hball⟩ := Metric.mem_nhds_iff.mp (mem_interior_iff_mem_nhds.mp h1)
  filter_upwards [Metric.ball_mem_nhds (1 : R) (half_pos hδ)] with x hx
  have hx' : dist x 1 < δ / 2 := hx
  have hxJ : x ∈ J := hball (Metric.mem_ball.mpr (by linarith))
  let B := (adjoin F ({x ^ n} : Set R))
  have hc : IsClosed (B : Set R) := B.toSubmodule.closed_of_finiteDimensional
  have h1' : (1 : R) ∈ J ∩ (B : Set R) := ⟨interior_subset h1, B.one_mem⟩
  obtain ⟨y,hy,hmin⟩ := (hJ.inter_right hc).exists_isMinOn ⟨1,h1'⟩
    (show ContinuousOn (fun y => dist y x) _ from (continuous_id.dist continuous_const).continuousOn)
  have hy' : dist y x ≤ dist 1 x := hmin h1'
  rw [dist_comm 1 x] at hy'
  let z := f y + (n : F)⁻¹ • (x^n)
  have hz : dist z x ≤ 1/2 * dist y x := by
    have h := hl.dist_le_mul y (interior_subset (hsub hy.1)) x (interior_subset (hsub hxJ))
    have he : dist z x = dist (f y) (f x) := by
      simpa only [f,sub_add_cancel,z] using dist_add_right (f y) (f x) ((n : F)⁻¹ • (x^n))
    rw [he]
    simpa only [NNReal.coe_div,NNReal.coe_one,NNReal.coe_ofNat] using h
  have hzJ : z ∈ J := hball (Metric.mem_ball.mpr (by linarith [dist_triangle z x 1]))
  have hzB : z ∈ B := B.add_mem (B.sub_mem hy.2 (B.smul_mem (B.pow_mem hy.2 n) _))
    (B.smul_mem (subset_adjoin (mem_singleton (x^n))) _)
  have hle : dist y x ≤ dist z x := hmin ⟨hzJ,hzB⟩
  have heq : y = x := dist_le_zero.mp (by linarith)
  subst y
  exact hy.2

theorem kpPolynomialRoots_conj {F R : Type} [Field F] [Ring R] [Algebra F R]
    {n : ℕ} {x : R} (h : (kpPolynomialRoots F n x).Nonempty) (e : R ≃ₐ[F] R) :
    (kpPolynomialRoots F n (e x)).Nonempty := by
  obtain ⟨y,hy,he⟩ := h
  refine ⟨e y, ?_, by rw [← map_pow,he]⟩
  rw [adjoin_singleton_eq_range_aeval] at hy ⊢
  obtain ⟨q,rfl⟩ := hy
  exact ⟨q, aeval_algHom_apply e.toAlgHom x q⟩

/-- The conjugation saturation of some identity neighborhood, including its
closure, consists entirely of elements admitting a polynomial root. -/
def KPSmallPolynomialRootsStatement : Prop :=
  ∀ (F R : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] [Ring R] [Algebra F R] [FiniteDimensional F R]
    [TopologicalSpace R] [IsModuleTopology F R] [IsTopologicalRing R] [Nontrivial R]
    [IsSemisimpleRing R] (n : ℕ), (n : F) ≠ 0 →
    (∀ᶠ x in 𝓝 (1 : R), x ∈ (adjoin F ({x ^ n} : Set R))) ∧
      ∃ W ∈ 𝓝 (1 : R), ∀ y ∈ closure (conjugationSaturation W), (kpPolynomialRoots F n y).Nonempty

set_option maxHeartbeats 800000 in
theorem kpSmallPolynomialRoots : KPSmallPolynomialRootsStatement := by
  intro F R _ _ _ _ _ _ _ _ _ _ _ _ _ n hn
  let : NontriviallyNormedField F := LocalGalois.localNormedField F
  let : CompleteSpace F := LocalGalois.localNormedField_complete F
  let : IsUltrametricDist F := LocalGalois.localNormedField_ultrametric F
  let : NormedRing R := BaseChange.finiteAlgebraNormedRing F R
  let : NormedAlgebra F R := BaseChange.finiteAlgebraNormedAlgebra F R
  let : LocallyCompactSpace R := locallyCompactSpace_of_finiteDimensional F R
  let : CompleteSpace R := FiniteDimensional.complete F R
  have hs := small_mem_adjoin_pow (R := R) hn
  refine ⟨hs, ?_⟩
  have hsurj : ((n : F) • ContinuousLinearMap.id F R).range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro y
    exact ⟨(n : F)⁻¹ • y, by simp [smul_smul,hn]⟩
  have hp : Filter.map (fun x : R => x ^ n) (𝓝 (1 : R)) = 𝓝 1 := by
    simpa only [one_pow] using (hasStrictFDerivAt_pow_one (F := F) (R := R) n).map_nhds_eq_of_surj hsurj
  let V := {y : R | (kpPolynomialRoots F n y).Nonempty}
  have hV : (1 : R) ∈ interior V := by
    rw [mem_interior_iff_mem_nhds,← hp,Filter.mem_map]
    exact hs.mono (fun x hx => ⟨x,hx,rfl⟩)
  have hv (u : Rˣ) (x : R) (hx : x ∈ interior V) : conjugationHomeomorph u x ∈ interior V := by
    rw [mem_interior_iff_mem_nhds] at hx ⊢
    apply mem_of_superset ((conjugationHomeomorph u).isOpenMap.image_mem_nhds hx)
    rintro _ ⟨y,hy,rfl⟩
    exact kpPolynomialRoots_conj hy (BaseChange.unitConjugationAlgEquiv (F := F) u)
  obtain ⟨U,hU,h1,hsub,hu⟩ := kpInvariantClopenAtOne F isOpen_interior hV hv
  refine ⟨U,hU.isOpen.mem_nhds h1,fun y hy => (show y ∈ V from interior_subset (hsub ?_))⟩
  refine closure_minimal ?_ hU.isClosed hy
  intro x hx
  obtain ⟨u,z,hz,rfl⟩ := mem_conjugationSaturation_iff.mp hx
  exact hu u z hz

end Langlands.KazhdanPatterson
