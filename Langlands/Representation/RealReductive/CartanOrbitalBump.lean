import Langlands.Representation.RealReductive.CartanConjugationSections
import Mathlib.Geometry.Manifold.Algebra.Monoid

/-! # Smooth sums of Cartan weights over conjugation fibres -/

noncomputable section

open Langlands.LinearLieGroup Langlands.QuotientIntegration Set Filter Topology
open scoped BigOperators ContDiff Manifold

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {h : LieSubalgebra ℝ R.lieAlgebra}

/-- Sum a weight on the Cartan coordinate over all preimages of an element under conjugation. -/
def cartanFiberSum (hR : R.IsConnectedRealPoints) (hh : R.IsCartanSubalgebra h)
    (b : A → ℝ) (g : R.zeroGroup) : ℝ :=
  ∑ᶠ z : (R.cartanConjOrbit hR hh ⁻¹' {g}), b (R.toUnits (z.val.2 : G) : A)

/-- A nonzero value of the fibre sum comes from a nonzero Cartan summand. -/
theorem support_cartanFiberSum_subset (hR : R.IsConnectedRealPoints) (hh : R.IsCartanSubalgebra h)
    (b : A → ℝ) :
    Function.support (R.cartanFiberSum hR hh b) ⊆
      R.cartanConjOrbit hR hh ''
        (Prod.snd ⁻¹' Function.support (fun t : R.cartanSubgroup h => b (R.toUnits (t : G) : A))) := by
  intro g hg
  by_contra hout
  apply hg
  apply finsum_eq_zero_of_forall_eq_zero
  intro z
  by_contra hz
  exact hout ⟨z.val, hz, z.property⟩

/-- A smooth ambient weight whose Cartan trace has compact regular support yields a smooth
function on the group by summation over the conjugation fibres. -/
theorem contMDiff_cartanFiberSum (hR : R.IsConnectedRealPoints) (hh : R.IsCartanSubalgebra h)
    (hz : R.zeroGroup = ⊤) {b : A → ℝ} (hb : ContDiff ℝ ∞ b)
    (hc : HasCompactSupport (fun t : R.cartanSubgroup h => b (R.toUnits (t : G) : A)))
    (hreg : ∀ t ∈ tsupport (fun t : R.cartanSubgroup h => b (R.toUnits (t : G) : A)),
      R.IsRegular (t : G)) :
    letI := R.expChartedSpace
    ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℝ) ∞
      (fun g : G => R.cartanFiberSum hR hh b ⟨g, hz.symm ▸ Subgroup.mem_top g⟩) := by
  classical
  let := R.expChartedSpace
  let := R.rangeChartedSpace
  let := R.isExpLieAlgebra_zeroGroupUnits.chartedSpace
  let j : G → R.zeroGroup := fun g => ⟨g, hz.symm ▸ Subgroup.mem_top g⟩
  have hj : Continuous j := continuous_id.subtype_mk _
  let C := tsupport (fun t : R.cartanSubgroup h => b (R.toUnits (t : G) : A))
  let p := R.cartanConjOrbit hR hh
  intro g
  change ContMDiffAt 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℝ) ∞ (fun x => R.cartanFiberSum hR hh b (j x)) g
  by_cases hg : j g ∈ p '' (Prod.snd ⁻¹' C)
  · have hgU : j g ∈ R.cartanRegularConjugates h := by
      rw [← R.image_cartanConjOrbit_regular hR hh]
      obtain ⟨z, hzC, hzg⟩ := hg
      exact ⟨z, hreg z.2 hzC, hzg⟩
    obtain ⟨hF, hcard⟩ := R.finite_natCard_cartanConjOrbit_fiber hR hh hgU
    let : Finite (p ⁻¹' {j g}) := hF
    let := Fintype.ofFinite (p ⁻¹' {j g})
    have hsections : ∀ i : p ⁻¹' {j g}, ∃ s : R.zeroGroup → LeftQuotient (R.cartanSubgroup h) ×
        R.cartanSubgroup h,
        s (j g) = i.val ∧ ContinuousAt s (j g) ∧ (∀ᶠ y in 𝓝 (j g), p (s y) = y) ∧
        ContMDiffAt 𝓘(ℝ, R.zeroGroupLieAlgebra) 𝓘(ℝ, A) ∞
          (fun y => (R.toUnits ((s (R.zeroGroupUnitsEquiv.symm y)).2 : G) : A))
          (R.zeroGroupUnitsEquiv (j g)) := by
      intro i
      have hi : p i.val = j g := i.property
      have hireg := R.cartanRegularConjugates_subset_regular hR hh hgU
      have hir := (R.isRegular_cartanConjOrbit_iff hR hh i.val).mp
        (show R.IsRegular (p i.val : G) from hi.symm ▸ hireg)
      simpa only [← hi] using R.exists_cartanConjOrbit_section hR hh i.val hir
    choose s hs hsc hsr hsm using hsections
    have hnear : ∀ᶠ y in 𝓝 (j g), Finite (p ⁻¹' {y}) ∧
        Nat.card (p ⁻¹' {y}) = Nat.card (p ⁻¹' {j g}) := by
      filter_upwards [(R.isOpen_cartanRegularConjugates hR hh).mem_nhds hgU] with y hy
      obtain ⟨hyF, hycard⟩ := R.finite_natCard_cartanConjOrbit_fiber hR hh hy
      exact ⟨hyF, hycard.trans hcard.symm⟩
    have : T2Space (LeftQuotient (R.cartanSubgroup h)) :=
      leftQuotient_t2Space _ (R.isClosed_cartanSubgroup h)
    have : T2Space R.zeroGroup := R.isClosedEmbedding_zeroGroupToUnits.isEmbedding.t2Space
    have he := eventually_fiberEquiv_of_local_sections s (fun i => ⟨hs i, hsc i, hsr i⟩) hnear
    have hjm : ContMDiffAt 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, R.zeroGroupLieAlgebra) ∞
        (fun x => R.zeroGroupUnitsEquiv (j x)) g := by
      apply R.isExpLieAlgebra_zeroGroupUnits.contMDiffAt_of_val
      exact ((R.isExpLieAlgebra.contMDiff_val ∞).comp (R.contMDiff_rangeEquiv_and_symm ∞).1).contMDiffAt
    refine (contMDiffAt_finsetSum (t := Finset.univ) (f := fun i x =>
      b (R.toUnits ((s i (j x)).2 : G) : A)) ?_).congr_of_eventuallyEq ?_
    · intro i _
      have hi := (hsm i).comp g hjm
      exact hb.contMDiff.contMDiffAt.comp g (by
        simpa only [Function.comp_def, ContinuousMulEquiv.symm_apply_apply] using hi)
    · filter_upwards [hj.continuousAt.eventually he, hj.continuousAt.eventually hnear]
        with x ⟨e, heq⟩ ⟨hxF, _⟩
      let : Finite (p ⁻¹' {j x}) := hxF
      let := Fintype.ofFinite (p ⁻¹' {j x})
      change (∑ᶠ z : (p ⁻¹' {j x}), b (R.toUnits (z.val.2 : G) : A)) =
        ∑ i : p ⁻¹' {j g}, b (R.toUnits ((s i (j x)).2 : G) : A)
      rw [finsum_eq_sum_of_fintype]
      exact Fintype.sum_equiv e.symm _ _ fun z => by rw [← heq (e.symm z), e.apply_symm_apply]
  · have hout := (R.isClosed_image_cartanConjOrbit_of_compact hR hh hc hreg).isOpen_compl.mem_nhds hg
    refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [hj.continuousAt.eventually hout] with x hx
    by_contra hne
    apply hx
    exact image_mono (preimage_mono (subset_tsupport _))
      (R.support_cartanFiberSum_subset hR hh b hne)

end Langlands.RealReductive.RealReductiveGroup
