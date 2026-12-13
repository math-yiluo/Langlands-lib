import Langlands.Representation.Archimedean.HarishChandraAdjointContraction
import Langlands.Representation.Archimedean.HarishChandraExponentialSliceFactorUniqueness
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-! # Uniqueness from the regular restriction on the group -/

noncomputable section

open Function MeasureTheory Set TopologicalSpace
open scoped ContDiff Manifold

set_option autoImplicit false

namespace Langlands.Archimedean

open Langlands.Analysis Langlands.Geometry.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [ChartedSpace H G]

local notation "Test" => ManifoldTestFunction I G

/-- Every point of the set has an open neighborhood on whose supported
manifold tests the distribution vanishes. -/
def ManifoldDistributionIsLocallyVanishingOn (D : Test →ₗ[ℂ] ℂ) (s : Set G) : Prop :=
  ∀ x ∈ s, ∃ U : Opens G, x ∈ U ∧ ManifoldDistributionIsVanishingOn I D U

variable [FiniteDimensional ℝ E] [T2Space G] [SecondCountableTopology G]

/-- The vanishing on supported tests is local, by a smooth partition
of unity on the compact support of the test. -/
theorem ManifoldDistributionIsLocallyVanishingOn.isVanishingOn
    [IsManifold I ∞ G] {D : Test →ₗ[ℂ] ℂ} {s : Set G}
    (hD : ManifoldDistributionIsLocallyVanishingOn I D s) :
    ManifoldDistributionIsVanishingOn I D s := by
  classical
  let : LocallyCompactSpace H := I.locallyCompactSpace
  let : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace H G
  choose V hV hDV using fun x : s => hD x x.property
  intro f hf
  have hCover : tsupport (f : G → ℂ) ⊆ ⋃ x : s, (V x : Set G) :=
    fun y hy => mem_iUnion.mpr ⟨⟨y, hf hy⟩, hV ⟨y, hf hy⟩⟩
  obtain ⟨ρ, hρ⟩ := SmoothPartitionOfUnity.exists_isSubordinate I
    (isClosed_tsupport (f := (f : G → ℂ))) (fun x => (V x : Set G))
    (fun x => (V x).isOpen) hCover
  let t (i : s) : Test :=
    ⟨fun y => f.val y * (ρ i y : ℂ),
      (contDiff_mul (𝕜 := ℝ) (𝔸 := ℂ)).contMDiff.comp
        (f.contMDiff.prodMk_space (Complex.ofRealCLM.contDiff.contMDiff.comp (ρ i).contMDiff)),
      f.hasCompactSupport.mul_right⟩
  have ht (i : s) : tsupport (t i : G → ℂ) ⊆ V i :=
    tsupport_mul_subset_right.trans ((tsupport_comp_subset Complex.ofReal_zero (ρ i)).trans (hρ i))
  have hfinite := ρ.locallyFinite.finite_nonempty_inter_compact f.hasCompactSupport
  let J := hfinite.toFinset
  have hsum : ∑ i ∈ J, t i = f := by
    apply Subtype.ext
    funext y
    simp only [Submodule.coe_sum, Finset.sum_apply]
    change (∑ i ∈ J, f.val y * (ρ i y : ℂ)) = f.val y
    by_cases hy : y ∈ tsupport (f : G → ℂ)
    · have hJ : ρ.finsupport y ⊆ J := by
        intro i hi
        exact hfinite.mem_toFinset.mpr ⟨y, (ρ.mem_finsupport y).mp hi, hy⟩
      rw [← Finset.mul_sum, ← Complex.ofReal_sum, ρ.sum_finsupport' y hy hJ, Complex.ofReal_one,
        mul_one]
    · have hz : f.val y = 0 := image_eq_zero_of_notMem_tsupport hy
      simp [hz]
  rw [← hsum, map_sum]
  exact Finset.sum_eq_zero fun i _ => hDV i (t i) (ht i)

variable [Group G] [LieGroup I ∞ G] [I.Boundaryless] [MeasurableSpace G] [BorelSpace G]

set_option maxHeartbeats 900000 in
/-- A conjugation-invariant Casimir eigen-distribution on a Harish-Chandra
class group is zero if it vanishes on all tests supported in the regular set. -/
theorem IsHarishChandraCasimirEigenDistribution.eq_zero_of_vanishingOn_regular
    (hclass : IsHarishChandraClass (G := G) I) (μ : Measure G) [μ.IsHaarMeasure]
    {D : Test →ₗ[ℂ] ℂ} {eigenvalue : ℂ}
    (hD : IsHarishChandraCasimirEigenDistribution I hclass D eigenvalue)
    (hreg : ManifoldDistributionIsVanishingOn I D {g | IsHarishChandraRegular I g}) :
    D = 0 := by
  have hloc : ManifoldDistributionIsLocallyVanishingOn I D univ := by
    intro g _
    obtain ⟨a, ha, hlim⟩ := hasSplitAdjointConjugacyLimit I hclass g
    obtain ⟨U, hU, hDU⟩ := hD.exists_isVanishingOn_of_isCompl I hclass μ a ha hreg
    obtain ⟨_, hk, k, rfl⟩ := mem_closure_iff.mp hlim U U.isOpen hU
    let c (x : G) := k * x * k⁻¹
    have hc : Continuous c := (contMDiff_conjugation I k).continuous
    let V : Opens G := ⟨c ⁻¹' (U : Set G), U.isOpen.preimage hc⟩
    refine ⟨V, hk, fun f hf => ?_⟩
    let F := conjugateManifoldTest I k⁻¹ f
    let c' (x : G) := k⁻¹ * x * (k⁻¹)⁻¹
    have hc' : Continuous c' := (contMDiff_conjugation I k⁻¹).continuous
    have hF : tsupport (F : G → ℂ) ⊆ c' ⁻¹' tsupport (f : G → ℂ) :=
      closure_minimal (fun y hy => subset_tsupport (f : G → ℂ) hy)
        ((isClosed_tsupport (f := (f : G → ℂ))).preimage hc')
    have hFU : tsupport (F : G → ℂ) ⊆ U := by
      intro y hy
      have h := hf (hF hy)
      change k * (k⁻¹ * y * (k⁻¹)⁻¹) * k⁻¹ ∈ U at h
      change y ∈ U
      simpa only [inv_inv, ← mul_assoc, mul_inv_cancel, one_mul, mul_inv_cancel_right] using h
    exact (hD.1.2 k⁻¹ f).symm.trans (hDU F hFU)
  have h := hloc.isVanishingOn I
  exact LinearMap.ext fun f => h f (subset_univ _)

end Langlands.Archimedean
