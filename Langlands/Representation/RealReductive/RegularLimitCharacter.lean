import Langlands.Representation.RealReductive.CayleyWallConnectedTranslation
import Langlands.Representation.RealReductive.AdjacentCharacterDifference
import Langlands.Representation.RealReductive.CompactCartanFormulaOrbitProof

/-! # Characters of limits with regular parameter -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Algebra Langlands.Algebra.HarishChandra Langlands.Archimedean
  Langlands.Geometry.Manifold Langlands.LinearLieGroup MeasureTheory
open scoped Classical ContDiff Manifold TensorProduct
namespace Langlands.RealReductive.RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
universe u v w i
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {t : LieSubalgebra ℝ R.lieAlgebra} {lam : t →ₗ[ℝ] ℂ} {Δ : Set (t →ₗ[ℝ] ℂ)}
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _
set_option maxHeartbeats 1400000

/-- In every theta-stable Cartan, every parameter with this infinitesimal
character takes real, nonzero values on the normalized coroots. -/
def HasRegularRealCorootValues (R : RealReductiveGroup A G) (χ : R.envelopingCenter →ₐ[ℂ] ℂ) : Prop :=
  ∀ (b : LieSubalgebra ℝ R.lieAlgebra) (hb : R.IsThetaStableCartan b) (ν : b →ₗ[ℝ] ℂ),
    R.cartanSliceParameterCharacter hb.1 (R.cartanSliceForm b ν) = χ →
      IsRealCorootRegular (R.complexCartanForm ν)

theorem hasRegularRealCorootValues_of_regular [ConnectedSpace G] (ht : R.IsCompactCartan t)
    (hΔ : R.IsPositiveSystem t Δ) (hl : R.IsHarishChandraParameter t lam)
    (hr : R.IsRegularParameter t lam) :
    R.HasRegularRealCorootValues (R.compactCartanCentralCharacter ht hΔ lam) := by
  intro b hb ν hχ
  let d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ ℂ := 0
  obtain ⟨τ,hτ,hp⟩ := R.exists_cartanWeightTransport_with_coroots R.isInnerType_of_connectedSpace ht hΔ hb d
  have he := (hτ.1 lam).trans hχ.symm
  rw [R.cartanSliceParameterCharacter_eq_complex, R.cartanSliceParameterCharacter_eq_complex] at he
  have hS := R.isSplitCartan_complexified splitCartanOfReductive b hb.1
  obtain ⟨w,hw⟩ := (highestWeightParameterCharacter_eq_iff hS _ _).mp he
  rw [← hw]
  exact (hp.weyl hS w).regular ht hr (IsHarishChandraParameter.re_eq_zero R ht hl)

theorem HasRegularRealCorootValues.normal_ne_zero {χ : R.envelopingCenter →ₐ[ℂ] ℂ}
    (hr : R.HasRegularRealCorootValues χ) {b : LieSubalgebra ℝ R.lieAlgebra}
    (hb : R.IsThetaStableCartan b) {α : b →ₗ[ℝ] ℂ} (P : R.RealCartanRootTriple b α)
    (ν : P.inverseCayleyCartan hb.1 →ₗ[ℝ] ℂ)
    (hχ : R.cartanSliceParameterCharacter (P.isThetaStableCartan_inverseCayleyCartan hb).1
      (R.cartanSliceForm _ ν) = χ) : ν (P.inverseCayleyNormal hb.1) ≠ 0 := by
  intro hz
  let T := P.inverseCayleyComplexEquiv hb.1
  have he : T (R.complexCartanOne P.coroot) =
      (-Complex.I) • R.complexCartanOne (P.inverseCayleyNormal hb.1) := by
    apply Subtype.ext
    refine (P.inverseCayleyComplexEquiv_coroot hb.1).trans ?_
    change (-Complex.I) ⊗ₜ[ℝ] P.compactDirection =
      (-Complex.I) • ((1 : ℂ) ⊗ₜ[ℝ] P.compactDirection)
    rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
  obtain ⟨_,ha⟩ := P.exists_normalized_coroot
  have ha' := ha.map (R.complexExpAdjoint ((Real.pi / 2 : ℂ) • P.rotationGenerator))
    T.toLinearEquiv (fun _ => rfl)
  obtain ⟨r,hn,heq⟩ := hr _ (P.isThetaStableCartan_inverseCayleyCartan hb) ν hχ _ _ ha'
  change R.complexCartanForm ν (T (R.complexCartanOne P.coroot)) = (r : ℂ) at heq
  rw [he, map_smul, R.complexCartanForm_one, hz, smul_zero] at heq
  exact hn (Complex.ofReal_eq_zero.mp heq.symm)

variable [ConnectedSpace G] [MeasurableSpace G] [BorelSpace G]
  {μ : Measure R.zeroGroup} [μ.IsHaarMeasure]
open private positiveRootsOfForm_dominant_regular from Langlands.Representation.RealReductive.CayleyLeviConnectedSeries
open private limit_expansions_matching from Langlands.Representation.RealReductive.AdjacentCharacterDifference

omit [MeasurableSpace G] [BorelSpace G] in
theorem IsLimitOfDiscreteSeries.regular_formula {δ : HilbertRepresentation.{v,w} G}
    (hl : R.IsLimitOfDiscreteSeries t lam Δ δ) (hr : R.IsRegularParameter t lam)
    {Θ : R.zeroGroup → ℂ} (hΘ : IsRegularCharacterFunction (R := R) δ 1 μ Θ) :
    R.IsDiscreteSeriesCharacterFormula t lam Θ := by
  rw [R.isDiscreteSeriesCharacterFormula_iff,
    positiveRootsOfForm_dominant_regular hl.1 hl.2.2.1 hl.2.2.2.1 hr]
  exact hl.compactCartanCharacter hΘ

/-- Uniqueness on the regular set for unitary limits of the same regular parameter. -/
theorem IsLimitOfDiscreteSeries.eq_regularCharacter_of_regular {δ : HilbertRepresentation.{v,w} G}
    {δ' : HilbertRepresentation.{v,i} G} (hl : R.IsLimitOfDiscreteSeries t lam Δ δ)
    (hl' : R.IsLimitOfDiscreteSeries t lam Δ δ') (hr : R.IsRegularParameter t lam)
    (hu : δ.IsUnitary) (hu' : δ'.IsUnitary) {Θ Θ' : R.zeroGroup → ℂ}
    (hΘ : IsRegularCharacterFunction (R := R) δ 1 μ Θ)
    (hΘ' : IsRegularCharacterFunction (R := R) δ' 1 μ Θ')
    {g : R.zeroGroup} (hg : R.IsRegular (g : G)) : Θ g = Θ' g := by
  let := R.t2Space
  let := R.secondCountableTopology
  have ht := hl.1
  have hΔ := hl.2.2.1
  have h₀ := R.zeroGroup_eq_top_of_isCompactCartan ht
  have hs := R.lieSplitComponent_eq_bot_of_isCompactCartan ht
  let e := (R.fullSliceEquiv h₀).symm
  have hn : R.IsNondegenerateParameter t lam Δ := fun α _ hα => hr α hα.1
  obtain ⟨hx,hm⟩ := limit_expansions_matching hl hn hu hΘ
  obtain ⟨hx',hm'⟩ := limit_expansions_matching hl' hn hu' hΘ'
  have hp := R.hasRealCorootValuesOnePair_compact ht (IsHarishChandraParameter.re_eq_zero R ht hl.2.1)
    (fun α _ hα _ hz => (hr α hα hz).elim)
  have hreg := hasRegularRealCorootValues_of_regular ht hΔ hl.2.1 hr
  apply sub_eq_zero.mp
  refine eq_zero_of_one_pair_of_weylMatching ht hΔ hp (hx.sub hx') (hm.sub hm') ?_ ?_ ?_ g hg
  · intro a x h
    have hconj := fun x => (R.isRegular_conjugate_iff a x).mpr
    exact congrArg₂ (· - ·) (R.fullSliceCharacter_conj h₀ hs hΘ a hconj h)
      (R.fullSliceCharacter_conj h₀ hs hΘ' a hconj h)
  · intro x h hf
    have hc : x ∈ R.compactCartanSubgroup t := R.mem_compactCartanSubgroup.mpr
      ⟨by rw [connectedComponentOfOne_eq_top]; trivial, hf⟩
    have hrefl : R.IsWeylConjugate t lam lam := by
      refine ⟨1, Subgroup.one_mem _, fun y hy => by simpa using hy, ?_⟩
      ext Y
      simp [weylAct_apply]
    exact sub_eq_zero.mpr ((compactCartanFormulaOrbit R t ht lam hl.2.1 hr lam hl'.2.1 hr Θ Θ'
      (hl.regular_formula hr hΘ) (hl'.regular_formula hr hΘ')).mpr hrefl (e x) hc h)
  · intro b hb α _ P _ ν he hz
    exact (hreg.normal_ne_zero hb P ν he hz).elim

end Langlands.RealReductive.RealReductiveGroup
