import Langlands.Automorphic.FixedProfileAnnihilatingPolynomials
import Langlands.Covering.CentralCoverCompactDifferentialPolynomial
import Langlands.Geometry.Manifold.LieGroupLocalEllipticEstimate

/-! # Fixed-profile interior derivative estimates on a finite central covering -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory Filter Set Topology
open scoped Classical CategoryTheory.MonObj ContDiff Manifold

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints InfiniteAdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Automorphic.UniformGrowthReduction
open Langlands.Geometry.Manifold RepresentationGrowth

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} (hπ : IsFiniteCentralCovering π)
  (Kinf : Subgroup (InfiniteAdelicGroupPoints F G))
  {L : Subgroup E} (hL : IsFiniteLevelSubgroup π L)
  {d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hsmooth)

local notation "Ai" => InfiniteAdelicGroupPoints F G
local notation "B" => coverSmoothLevel π L
local notation "Z" => AdelicEnvelopingCenter F G hsmooth
local notation "U" => AdelicEnvelopingAlgebra F G hsmooth
local notation "Act" => plotSmoothEnvelopingAction F G hsmooth hcalc
local notation "act" => coverSmoothLevelEnvelopingAction hπ hsmooth hcalc hL

/-- Every fixed enveloping derivative of the functions with a common central ideal
and compact profiles is controlled by one compact supremum of right translates. -/
def CoverFixedProfileInteriorStatement : Prop :=
  have := ‹LocallyOfFiniteType G.X.hom›;
  IsConnectedReductive G → CompactIwasawa.IsMaximalCompact Kinf →
  ∀ (J : Ideal Z), Module.Finite ℂ (Z ⧸ J.restrictScalars ℂ) →
  ∀ (W : Submodule ℂ (infiniteSubgroupPreimage π Kinf → ℂ)), FiniteDimensional ℂ W →
  ∀ D : U, ∃ (C : Set E) (A : ℝ), IsCompact C ∧ 0 ≤ A ∧
    ∀ f : B, (∀ z ∈ J, act z.val f = 0) → HasCoverCompactProfiles Kinf W f.val →
      ∀ (x : E) (M : ℝ), (∀ y ∈ C, ‖f.val (x * y)‖ ≤ M) → ‖(act D f).val x‖ ≤ A * M

set_option maxHeartbeats 1000000 in
theorem coverFixedProfileInterior : CoverFixedProfileInteriorStatement hπ Kinf hL hsmooth hcalc := by
  intro hG hK J hJ W hW D
  let := fun v : NumberField.InfinitePlace F => InfinitePlaceGroupPoints.completionRCLike F v
  let := smoothChartedSpace F G hsmooth
  let := smoothLieGroup F G hsmooth
  let : LieGroup 𝓘(ℝ, smoothModel F d) (minSmoothness ℝ 3) Ai := LieGroup.of_le (n := ∞) (by simp)
  obtain ⟨n, X, I, hspan, hcurve, hcent⟩ := adelicAdaptedCasimir F G Kinf hsmooth hG hK
  let iX (i : Fin n) : U := coverDirectionalEnveloping hsmooth (X i)
  let Uc : U := (2 : ℂ) • ∑ j ∈ I, iX j ^ 2
  let Us : U := ∑ i, iX i ^ 2
  let z : Z := ⟨Us - Uc, hcent⟩
  have hsum : act Us = act z.val + act Uc := by
    rw [← map_add]
    change act Us = act (Us - Uc + Uc)
    rw [sub_add_cancel]
  have hcomm : Commute (act z.val) (act Uc) :=
    (Commute.symm (Subalgebra.mem_center_iff.mp z.property Uc : Commute _ _)).map act
  obtain ⟨p, hp, hpAnn⟩ := monic_evaluation_mem_cofinite_ideal J hJ z
  obtain ⟨q, hq, hqAnn⟩ := coverCompactDifferentialPolynomial hπ Kinf hL hsmooth hcalc X I W hW hcurve
  obtain ⟨r, hr, hAnn⟩ := commonPolynomial_add (act z.val) (act Uc) hcomm p q hp hq
  have hkill (f : B) (hf : ∀ z ∈ J, act z.val f = 0)
      (hprof : HasCoverCompactProfiles Kinf W f.val) :
      act (Polynomial.aeval Us r) f = 0 := by
    rw [← Polynomial.aeval_algHom_apply, hsum]
    apply hAnn
    · have hp₀ := hf (Polynomial.aeval z p) hpAnn
      change (((act).comp (Subalgebra.center ℂ U).val) (Polynomial.aeval z p)) f = 0 at hp₀
      rw [← Polynomial.aeval_algHom_apply] at hp₀
      exact hp₀
    · exact hqAnn f hprof
  let wsq : MonoidAlgebra ℂ (FreeMonoid (Fin n)) :=
    ∑ i, MonoidAlgebra.single (FreeMonoid.of i * FreeMonoid.of i) 1
  have hΨsq : wordHom F G hsmooth X wsq = Us := by
    simp only [wsq, Us, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [← mul_one (1 : ℂ), ← MonoidAlgebra.single_mul_single, map_mul, wordHom_of, pow_two]
    rfl
  have hsqhom : IsHomogeneous wsq 2 := by
    intro w hw
    rw [MonoidAlgebra.coeff_sum] at hw
    obtain ⟨i, _, hwi⟩ := Finset.mem_biUnion.mp (Finsupp.support_finsetSum hw)
    rw [MonoidAlgebra.coeff_single] at hwi
    rw [Finset.mem_singleton.mp (Finsupp.support_single_subset hwi), FreeMonoid.length_mul,
      FreeMonoid.length_of]
  let m := r.natDegree
  let Ptop : MonoidAlgebra ℂ (FreeMonoid (Fin n)) := wsq ^ m
  let Plow : MonoidAlgebra ℂ (FreeMonoid (Fin n)) := ∑ k ∈ Finset.range m, r.coeff k • wsq ^ k
  have hPsum : Ptop + Plow = Polynomial.aeval wsq r := by
    rw [Polynomial.aeval_eq_sum_range, Finset.sum_range_succ, hr.coeff_natDegree, one_smul, add_comm]
  have hWord : wordHom F G hsmooth X (Ptop + Plow) = Polynomial.aeval Us r := by
    rw [hPsum, ← Polynomial.aeval_algHom_apply, hΨsq]
  have htop : ∀ w ∈ Ptop.coeff.support, w.length = 2 * m := hsqhom.pow m
  have hlow : ∀ w ∈ Plow.coeff.support, w.length < 2 * m :=
    isLower_sum _ _ _ fun k hk => ((hsqhom.pow k).smul _).isLower (by
      have := Finset.mem_range.mp hk
      omega)
  have hsym : ∀ ξ : smoothModel F d →ₗ[ℝ] ℝ, ξ ≠ 0 → lieWordSymbol X ξ Ptop ≠ 0 := by
    intro ξ hξ
    have hω : lieWordSymbol X ξ wsq = ((∑ i, ξ (X i) ^ 2 : ℝ) : ℂ) := by
      simp only [wsq, map_sum, lieWordSymbol, MonoidAlgebra.lift_single, one_smul, map_mul,
        FreeMonoid.lift_eval_of]
      push_cast
      simp only [pow_two]
      rfl
    have hex : ∃ i, ξ (X i) ≠ 0 := by
      by_contra hne
      simp only [not_exists, not_not] at hne
      apply hξ
      have hle : Submodule.span ℝ (range X) ≤ LinearMap.ker ξ := by
        rw [Submodule.span_le]
        rintro _ ⟨i, rfl⟩
        exact hne i
      rw [hspan, top_le_iff, LinearMap.ker_eq_top] at hle
      exact hle
    obtain ⟨i, hi⟩ := hex
    have hpos : 0 < ∑ i, ξ (X i) ^ 2 :=
      Finset.sum_pos' (fun j _ => sq_nonneg _) ⟨i, Finset.mem_univ _, by positivity⟩
    rw [map_pow, hω]
    exact pow_ne_zero _ (by exact_mod_cast hpos.ne')
  obtain ⟨Q, rfl⟩ := wordHom_surjective F G hsmooth X hspan D
  obtain ⟨o, ho, hπo⟩ := hπ.isCoveringMap.isLocalHomeomorph (1 : E)
  have ho₁ : o (1 : E) = 1 := (congrFun hπo 1).symm.trans (map_one π)
  let O := ofInfinite F G ⁻¹' o.target
  have hO : IsOpen O := o.open_target.preimage (ofInfinite F G).continuous
  have hO₁ : 1 ∈ O := by
    change ofInfinite F G 1 ∈ o.target
    rw [map_one, ← ho₁]
    exact o.map_source ho
  let lift (y : Ai) := o.symm (ofInfinite F G y)
  have hLift : ContinuousOn lift O :=
    o.continuousOn_symm.comp (ofInfinite F G).continuous.continuousOn (fun _ hy => hy)
  have hLiftπ (y : Ai) (hy : y ∈ O) : π (lift y) = ofInfinite F G y :=
    (congrFun hπo _).trans (o.right_inv hy)
  have hLift₁ : lift 1 = 1 := by
    change o.symm (ofInfinite F G 1) = 1
    rw [map_one, ← ho₁, o.left_inv ho]
  obtain ⟨K, C, hKc, hKO, hC, hest⟩ := lieGroupLocalEllipticEstimate (smoothModel F d)
    Ai n (2 * m) X Ptop Plow htop hlow hsym Q O hO hO₁
  refine ⟨lift '' K, C, hKc.image_of_continuousOn (hLift.mono hKO), hC, fun f hf hprof x M hM => ?_⟩
  let φ (y : Ai) := f.val (x * lift y)
  let hfSmooth := isSmoothFunction_of_coverSmoothLevel hL f
  have hGerm (y : Ai) (hy : y ∈ O) {s : InfinitePlotSmoothFunctions F G}
      (hs : IsArchimedeanSlice π f.val (x * lift y) s.val) :
      φ =ᶠ[𝓝 y] (plotSmoothLeftTranslation F G y⁻¹ s).val := by
    have hc : ContinuousAt (fun t => (lift y)⁻¹ * lift t) y :=
      continuousAt_const.mul (hLift.continuousAt (hO.mem_nhds hy))
    have ht : Tendsto (fun t => (lift y)⁻¹ * lift t) (𝓝 y) (𝓝 1) := by
      simpa only [inv_mul_cancel] using hc.tendsto
    filter_upwards [ht (hs.eventually_apply_infinite hπ hL f.property.2.2), hO.mem_nhds hy] with t hst htO
    change f.val ((x * lift y) * ((lift y)⁻¹ * lift t)) =
      s.val (infinite F G (π ((lift y)⁻¹ * lift t))) at hst
    simpa only [φ, mul_assoc, mul_inv_cancel_left, map_mul, map_inv, hLiftπ y hy, hLiftπ t htO,
      infinite_ofInfinite, plotSmoothLeftTranslation_apply] using hst
  have hLocal (y : Ai) (hy : y ∈ O) :
      ∃ g : Ai → ℂ, ContMDiff 𝓘(ℝ, smoothModel F d) 𝓘(ℝ, ℂ) ∞ g ∧
        φ =ᶠ[𝓝 y] g ∧ lieWordAction X (Ptop + Plow) g y = 0 := by
    obtain ⟨s, hs⟩ := hfSmooth.2.1 (x * lift y)
    let g := plotSmoothLeftTranslation F G y⁻¹ s
    refine ⟨g.val, (isPlotSmooth_iff_contMDiff F G hsmooth _).mp g.property, hGerm y hy hs, ?_⟩
    rw [← plotSmoothEnvelopingAction_wordHom F G hsmooth hcalc, hWord]
    change (Act (Polynomial.aeval Us r) (plotSmoothLeftTranslation F G y⁻¹ s)).val y = 0
    rw [plotSmoothEnvelopingAction_leftTranslation hcalc, plotSmoothLeftTranslation_apply, inv_mul_cancel,
      ← coverEnvelopingValue_of_slice hcalc hπ hfSmooth _ hs,
      ← coverSmoothLevelEnvelopingAction_apply hπ hsmooth hcalc hL, hkill f hf hprof]
    rfl
  obtain ⟨s, hs⟩ := hfSmooth.2.1 x
  have hs₁ : IsArchimedeanSlice π f.val (x * lift 1) s.val := by rw [hLift₁, mul_one]; exact hs
  have hg₁ : φ =ᶠ[𝓝 (1 : Ai)] s.val := by
    filter_upwards [hGerm 1 hO₁ hs₁] with t ht
    simpa only [inv_one, plotSmoothLeftTranslation_apply, one_mul] using ht
  have he := hest φ hLocal s.val ((isPlotSmooth_iff_contMDiff F G hsmooth _).mp s.property)
    hg₁ M (fun y hy => hM _ ⟨y, hy, rfl⟩)
  rw [← plotSmoothEnvelopingAction_wordHom F G hsmooth hcalc,
    ← coverEnvelopingValue_of_slice hcalc hπ hfSmooth _ hs] at he
  exact he

/-- With the level, central ideal and profiles fixed, a value bound of nonnegative
height exponent gives a derivative bound with the same exponent. -/
theorem coverFixedProfileDerivativeHeightBound (hG : IsConnectedReductive G)
    (hK : CompactIwasawa.IsMaximalCompact Kinf)
    (J : Ideal Z) (hJ : Module.Finite ℂ (Z ⧸ J.restrictScalars ℂ))
    (W : Submodule ℂ (infiniteSubgroupPreimage π Kinf → ℂ)) (hW : FiniteDimensional ℂ W)
    {N : ℕ} (rho : MatrixRepresentation G (Fin N)) (hN : 0 < N)
    {R : ℝ} (hR : 0 ≤ R) (D : U) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ f : B, (∀ z ∈ J, act z.val f = 0) →
      HasCoverCompactProfiles Kinf W f.val →
      ∀ s : ℝ, 0 ≤ s → (∀ x, ‖f.val x‖ ≤ s * adelicHeight F G rho (π x) ^ R) →
        ∀ x, ‖(act D f).val x‖ ≤ C * s * adelicHeight F G rho (π x) ^ R := by
  obtain ⟨T, B₀, hT, hB₀, hInterior⟩ :=
    coverFixedProfileInterior hπ Kinf hL hsmooth hcalc hG hK J hJ W hW D
  let H := adelicHeight F G rho
  obtain ⟨b, hb⟩ := (hT.image ((continuous_adelicHeight F G rho hN).comp hπ.isCoveringMap.continuous)).bddAbove
  let n := max 1 b
  have hn : 0 ≤ n := zero_le_one.trans (le_max_left _ _)
  let θ := n ^ R
  have hθ : 0 ≤ θ := Real.rpow_nonneg hn _
  refine ⟨B₀ * θ, mul_nonneg hB₀ hθ, fun f hf hprof s hs hsHeight x => ?_⟩
  have hH (y : E) : 0 ≤ H (π y) := zero_le_one.trans (one_le_adelicHeight F G rho hN (π y))
  have hLocal (y : E) (hy : y ∈ T) : ‖f.val (x * y)‖ ≤ (s * θ) * H (π x) ^ R := by
    have hHy : H (π y) ≤ n := (hb ⟨y, hy, rfl⟩).trans (le_max_right _ _)
    have hmul : H (π (x * y)) ≤ H (π x) * n := by
      rw [map_mul]
      exact (adelicHeight_mul_le F G rho hN _ _).trans
        (mul_le_mul_of_nonneg_left hHy (hH x))
    calc
      _ ≤ s * H (π (x * y)) ^ R := hsHeight _
      _ ≤ s * (H (π x) * n) ^ R :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (hH _) hmul hR) hs
      _ = (s * θ) * H (π x) ^ R := by rw [Real.mul_rpow (hH _) hn]; dsimp [θ]; ring
  exact (hInterior f hf hprof x _ hLocal).trans_eq (by ring)

end Langlands.Covering.CentralCover
