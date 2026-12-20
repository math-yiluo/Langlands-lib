import Langlands.Endoscopy.SimultaneousTransfer.RegularTests
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.LocallyConstant.Algebra

/-! # Interpolation of finitely many normalized twisted orbital integrals -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory TopologicalSpace
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer

open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open QuotientIntegration HarmonicAnalysis
open scoped PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u

namespace Source
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {α : G ≅ G} (D : Source α) (d : D.Converges) (p : Regular α)

/-- A test vanishing on a whole orbit has zero normalized integral there. -/
private theorem normalized_zero (f : SchwartzBruhat (rationalPoints G))
    (vanishes : ∀ x ∈ Set.range (cosetOrbit (rationalTwist α) p.val (D.le p)), f x = 0) :
    D.normalized d p f = 0 := by
  have hz : weightedOrbit (rationalTwist α) p.val (D.le p) D.ω f = 0 := by
    unfold weightedOrbit
    split
    · funext q
      obtain ⟨g, rfl⟩ := Quotient.exists_rep q
      rw [descend_mk, Pi.zero_apply,
        vanishes ((rationalTwist α).conj g p.val) ⟨Quotient.mk _ g, rfl⟩, mul_zero]
    · rfl
  change sqrtDiscriminant α p.val * orbital (rationalTwist α) p.val (D.le p)
    (D.neutral p) D.ω f = 0
  simp [orbital, hz]

/-- Inside any assigned open neighborhood take a compact open on which the
character has positive real part along the orbit. Its indicator detects `p`. -/
private theorem exists_detecting_test
    (proper : IsProperMap (cosetOrbit (rationalTwist α) p.val (D.le p)))
    (ker : (rationalTwist α).centralizer p.val ≤ D.ω.ker)
    (disc : sqrtDiscriminant α p.val ≠ 0)
    {U : Set (rationalPoints G)} (hU : IsOpen U) (hp : p.val ∈ U) :
    ∃ f : SchwartzBruhat (rationalPoints G), Function.support f ⊆ U ∧
      D.normalized d p f ≠ 0 := by
  let : TotallyDisconnectedSpace (rationalPoints G) :=
    rationalPoint_totallyDisconnectedSpace_of_localField F G.X
  obtain ⟨V, hV, hpV, hω⟩ := D.positive_near p proper ker
  obtain ⟨C, hC, hpC, hsub⟩ := exists_compact_subset (hU.inter hV) ⟨hp, hpV⟩
  obtain ⟨K, hK, hpK, hKC⟩ := exists_isClopen_mem_of_isOpen isOpen_interior hpC
  have hKC' : K ⊆ C := hKC.trans interior_subset
  have hc : IsCompact K := hC.of_isClosed_subset hK.isClosed hKC'
  let f : SchwartzBruhat (rationalPoints G) := ⟨K.indicator 1,
    (LocallyConstant.charFn ℂ hK).isLocallyConstant,
    HasCompactSupport.of_support_subset_isCompact hc Set.support_indicator_subset⟩
  refine ⟨f, ?_, ?_⟩
  · exact Set.support_indicator_subset.trans (hKC'.trans (hsub.trans Set.inter_subset_left))
  change sqrtDiscriminant α p.val * orbital (rationalTwist α) p.val (D.le p)
    (D.neutral p) D.ω f ≠ 0
  apply mul_ne_zero disc
  let π := cosetOrbit (rationalTwist α) p.val (D.le p)
  let W := weightedOrbit (rationalTwist α) p.val (D.le p) D.ω f
  have val (g : rationalPoints G) : W (Quotient.mk _ g) =
      (D.ω g : ℂ) * K.indicator 1 ((rationalTwist α).conj g p.val) := by
    unfold W weightedOrbit
    rw [dite_eq_left ((D.le p).trans ker)]
    rfl
  have pos (q) (hq : π q ∈ K) : 0 < (W q).re := by
    obtain ⟨g, rfl⟩ := Quotient.exists_rep q
    change (rationalTwist α).conj g p.val ∈ K at hq
    rw [val, Set.indicator_of_mem hq, Pi.one_apply, mul_one]
    exact hω g (hsub (hKC' hq)).2
  have nonneg : 0 ≤ fun q => (W q).re := by
    intro q
    by_cases hq : π q ∈ K
    · exact (pos q hq).le
    obtain ⟨g, rfl⟩ := Quotient.exists_rep q
    change (rationalTwist α).conj g p.val ∉ K at hq
    change 0 ≤ (W (Quotient.mk _ g)).re
    rw [val, Set.indicator_of_notMem hq, mul_zero, Complex.zero_re]
  let : (D.neutral p).ν.IsOpenPosMeasure := (D.neutral p).compat.isOpenPosMeasure
  have hne : (π ⁻¹' K).Nonempty := by
    refine ⟨Quotient.mk _ (1 : rationalPoints G), ?_⟩
    change (rationalTwist α).conj 1 p.val ∈ K
    rwa [TwistedSpace.conj_one]
  have hi : Integrable W (D.neutral p).ν := d p f
  have hr : 0 < ∫ q, (W q).re ∂(D.neutral p).ν := by
    apply (integral_pos_iff_support_of_nonneg nonneg hi.re).mpr
    exact lt_of_lt_of_le ((hK.isOpen.preimage proper.continuous).measure_pos _ hne)
      (measure_mono fun q hq => (pos q hq).ne')
  change (∫ q, W q ∂(D.neutral p).ν) ≠ 0
  intro hzero
  have eq : (∫ q, (W q).re ∂(D.neutral p).ν) = (∫ q, W q ∂(D.neutral p).ν).re :=
    integral_re hi
  rw [eq, hzero, Complex.zero_re] at hr
  exact lt_irrefl _ hr

end Source

/-- Prescribe the normalized orbital values at finitely many distinct rational
classes while keeping the test supported in the given open set. -/
theorem orbitalInterpolation : OrbitalInterpolationStatement.{u} := by
  classical
  intro F _ _ _ _ G _ _ _ α D d S sep proper ker disc U hU mem b
  let O (j : ↥S) := Set.range (cosetOrbit (rationalTwist α) j.val.val (D.le j.val))
  have tests (i : ↥S) : ∃ f : SchwartzBruhat (rationalPoints G),
      Function.support f ⊆ U ∧ D.normalized d i.val f ≠ 0 ∧
      ∀ j : ↥S, j ≠ i → D.normalized d j.val f = 0 := by
    let others := ⋃ j : {j : ↥S // j ≠ i}, O j.val
    have closed : IsClosed others :=
      isClosed_iUnion_of_finite fun j => (proper j.val).isClosed_range
    have outside : i.val.val ∉ others := by
      intro h
      obtain ⟨j, q, hq⟩ := Set.mem_iUnion.mp h
      obtain ⟨g, rfl⟩ := Quotient.exists_rep q
      exact j.property (sep j.val i ⟨g, Subgroup.mem_top _, hq⟩)
    obtain ⟨f, hf, hne⟩ := D.exists_detecting_test d i.val (proper i) (ker i) (disc i)
      (hU.inter closed.isOpen_compl) ⟨mem i, outside⟩
    refine ⟨f, hf.trans Set.inter_subset_left, hne, ?_⟩
    intro j hji
    apply D.normalized_zero d j.val f
    intro x hx
    by_contra h
    exact (hf h).2 (Set.mem_iUnion.mpr ⟨⟨j, hji⟩, hx⟩)
  choose f hf hne hz using tests
  let c (i : ↥S) := b i / D.normalized d i.val (f i)
  refine ⟨∑ i, c i • f i, ?_, ?_⟩
  · intro x hx
    by_contra h
    apply hx
    rw [Submodule.coe_sum, Finset.sum_apply]
    apply Finset.sum_eq_zero
    intro i _
    have hi : f i x = 0 := by
      by_contra hfx
      exact h (hf i hfx)
    change c i * f i x = 0
    rw [hi, mul_zero]
  · intro i
    rw [map_sum, Finset.sum_eq_single i]
    · rw [map_smul, smul_eq_mul]
      exact div_mul_cancel₀ _ (hne i)
    · intro j _ hji
      rw [map_smul, hz j i hji.symm, smul_zero]
    · exact fun h => (h (Finset.mem_univ i)).elim

end Langlands.Endoscopy.SimultaneousTransfer
