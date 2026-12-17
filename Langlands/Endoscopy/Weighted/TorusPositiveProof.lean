import Langlands.Endoscopy.Weighted.TorusPositive
import Langlands.Ngo.Nonstandard.TorusIntegralModelProof
import Langlands.Ngo.Nonstandard.ProPPowerProof
import Langlands.Representation.Plancherel.RationalNormKernelTopology
import Langlands.Representation.Plancherel.TorusNormKernelCompactnessProof

/-! # Positive subgroup and the maximal pro-p property -/

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj ValuativeRel Topology
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology Langlands.Cohomology
open Langlands.Ngo.Nonstandard Langlands.Plancherel

namespace Langlands.Endoscopy.Weighted

universe u

private theorem tendsto_pow_of_proP {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] {p : ℕ} {V : Subgroup G} (hV : IsProPSubgroup p V)
    {x : G} (hx : x ∈ V) : Tendsto (fun n : ℕ => x ^ (p ^ n)) atTop (𝓝 1) := by
  have := hV.compactSpace
  have := hV.totallyDisconnectedSpace
  let y : V := ⟨x, hx⟩
  suffices h : Tendsto (fun n : ℕ => y ^ (p ^ n)) atTop (𝓝 1) from tendsto_subtype_rng.mp h
  refine tendsto_nhds.mpr fun s hs h1 => ?_
  obtain ⟨N, hN⟩ := ProfiniteGrp.exist_openNormalSubgroup_sub_open_nhds_of_one hs h1
  obtain ⟨m, hm⟩ := hV.isPGroup N (QuotientGroup.mk' N.toSubgroup y)
  rw [← map_pow] at hm
  have hmem : y ^ (p ^ m) ∈ N.toSubgroup := (QuotientGroup.eq_one_iff _).mp hm
  filter_upwards [eventually_ge_atTop m] with n hn
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hn
  change y ^ (p ^ (m + k)) ∈ s
  rw [pow_add, pow_mul]
  exact hN (N.pow_mem hmem _)

private theorem proP_of_tendsto_pow {G : Type*} [Group G] [TopologicalSpace G]
    [TotallyDisconnectedSpace G] {p : ℕ} (hp : p.Prime) (V : Subgroup G)
    (hc : IsCompact (V : Set G))
    (hv : ∀ x ∈ V, Tendsto (fun n : ℕ => x ^ (p ^ n)) atTop (𝓝 1)) : IsProPSubgroup p V := by
  refine ⟨hp, isCompact_iff_compactSpace.mp hc, inferInstance, ?_⟩
  intro N z
  refine Quotient.inductionOn' z ?_
  intro y
  have ht : Tendsto (fun n : ℕ => y ^ (p ^ n)) atTop (𝓝 1) :=
    tendsto_subtype_rng.mpr (hv y y.property)
  obtain ⟨m, hm⟩ := (ht.eventually (N.isOpen.mem_nhds N.one_mem)).exists
  exact ⟨m, (QuotientGroup.eq_one_iff _).mpr hm⟩

/-- The points of p-power convergence form an open largest pro-p subgroup. -/
theorem torusPositive_properties {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (T : CommGroupScheme (Spec (CommRingCat.of F)))
    [IsAffine T.X.left] (hT : IsTorus T.toGrp) : TorusPositiveStatement T hT := by
  let : TopologicalSpace (rationalPoints T.toGrp) := rationalPointTopology F T.X
  have : Smooth T.toGrp.X.hom := hT.smooth
  let : IsTopologicalGroup (rationalPoints T.toGrp) := rationalPoint_isTopologicalGroup F T.toGrp
  let : T2Space (rationalPoints T.toGrp) := rationalPoint_t2Space F T.toGrp
  let : TotallyDisconnectedSpace (rationalPoints T.toGrp) :=
    rationalPoint_totallyDisconnectedSpace_of_localField F T.X
  let P := torusPositive T hT
  let K := rationalCommonNormKernel T.toGrp
  let p := ringChar 𝓀[F]
  obtain ⟨M⟩ := torusIntegralModel F T hT
  have hM := M.localField_isProP_congruenceSubgroupAt 1
  have hp : p.Prime := hM.prime
  have hmax (V : Subgroup (rationalPoints T.toGrp)) (hV : IsProPSubgroup p V) : V ≤ P :=
    fun _ hx => tendsto_pow_of_proP hV hx
  have ho : IsOpen (P : Set (rationalPoints T.toGrp)) :=
    Subgroup.isOpen_mono (hmax _ hM) (M.localFieldCongruenceOpenSubgroup 1).isOpen
  have hPK : P ≤ K := by
    intro x hx
    have ht : Tendsto (fun n : ℕ => x ^ (p ^ n)) atTop (𝓝 1) := hx
    obtain ⟨m, hm⟩ := (ht.eventually ((isOpen_rationalCommonNormKernel T.toGrp).mem_nhds
      K.one_mem)).exists
    refine (mem_rationalCommonNormKernel_iff_valuation _ _).mpr fun χ => ?_
    have he := (mem_rationalCommonNormKernel_iff_valuation T.toGrp (x ^ (p ^ m))).mp hm χ
    rw [map_pow, toAdd_pow, AddMonoidHom.nsmul_apply, nsmul_eq_mul] at he
    exact (mul_eq_zero.mp he).resolve_left (by exact_mod_cast pow_ne_zero m hp.ne_zero)
  have hK := torusNormKernelCompactness F T.toGrp hT
  have hc : IsCompact (P : Set (rationalPoints T.toGrp)) :=
    hK.of_isClosed_subset (OpenSubgroup.isClosed ⟨P, ho⟩) hPK
  have hP : IsProPSubgroup p P := proP_of_tendsto_pow hp P hc (fun _ hx => hx)
  refine ⟨ho, hP, hPK, hmax, ?_⟩
  intro V _ hV _ hcop
  refine le_antisymm (hmax _ hV) ?_
  intro x hx
  obtain ⟨y, hy, rfl⟩ := (proPPower P p (V.relIndex K) hP hcop).surjOn hx
  exact V.pow_relIndex_mem (hPK hy)

end Langlands.Endoscopy.Weighted
