import Langlands.Representation.Archimedean.RankOneNullFiberAverage
import Langlands.HarmonicAnalysis.Distribution.RankOneRadialTest

/-! # The weak quadratic equation on a null orbit box -/
set_option autoImplicit false


noncomputable section

open Set MeasureTheory TopologicalSpace Module
open scoped ContDiff Distributions
open Langlands.Analysis Langlands.HarmonicAnalysis

namespace Langlands.Archimedean

variable {Z E : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {U : Opens (Z × ℝ)} {Ω : Opens E} {l r : ℝ}

local notation "O" => Fin 2 → ℝ
local notation "V" => Fin 3 → ℝ
local notation "P" => (Z × ℝ) × O
local notation "Q" => (openIntervalBox 2 l r)
local notation "W" => productTestDomain U Q

variable (C : LinearMap.BilinForm ℝ Z) (hC : C.Nondegenerate)

/-- The central Laplacian acts in the first factor, keeping the quadratic coordinate fixed. -/
def rankOneCentralLaplacianTest : 𝓓(U, ℝ) →L[ℝ] 𝓓(U, ℝ) :=
  let b := Module.finBasis ℝ Z
  ∑ i, (TestFunction.lineDerivCLM ℝ (n := ⊤) (b i, (0 : ℝ))).comp
    (TestFunction.lineDerivCLM ℝ (C.dualBasis hC b i, (0 : ℝ)))

omit [FiniteDimensional ℝ Z] in
private theorem horizontal_line (g : 𝓓(U, ℝ)) (z w : Z) (q : ℝ) :
    (TestFunction.lineDerivCLM ℝ (w, (0 : ℝ)) g : 𝓓(U, ℝ)) (z, q) =
      fderiv ℝ (fun x => g (x, q)) z w := by
  have h : HasFDerivAt (fun x : Z => (x, q)) (ContinuousLinearMap.inl ℝ Z ℝ) z :=
    (hasFDerivAt_id z).prodMk (hasFDerivAt_const q z)
  rw [lineDerivCLM_smoothTest_apply]
  change _ = fderiv ℝ (g ∘ (fun x : Z => (x, q))) z w
  rw [(((g.contDiff.differentiable (by simp)) (z, q)).hasFDerivAt.comp z h).fderiv]
  rfl

theorem rankOneCentralLaplacianTest_apply (g : 𝓓(U, ℝ)) (z : Z) (q : ℝ) :
    rankOneCentralLaplacianTest C hC g (z, q) =
      bilinFormLaplacian C hC (Module.finBasis ℝ Z) (fun x => g (x, q)) z := by
  let b := Module.finBasis ℝ Z
  let d := C.dualBasis hC b
  let f : Z → ℝ := fun x => g (x, q)
  have hf : ContDiff ℝ 2 f := (g.contDiff.of_le (by simp)).comp (contDiff_id.prodMk contDiff_const)
  have hs {ι : Type} [Fintype ι] (u : ι → 𝓓(U, ℝ)) :
      (∑ i, u i) (z, q) = ∑ i, u i (z, q) := by
    change (FunLike.coeAddMonoidHom 𝓓(U, ℝ) (Z × ℝ) ℝ (∑ i, u i)) (z, q) = _
    rw [map_sum, Finset.sum_apply]
    rfl
  simp only [rankOneCentralLaplacianTest, sum_apply, hs,
    ContinuousLinearMap.comp_apply, horizontal_line, bilinFormLaplacian, iteratedFDeriv_two_apply,
    Fin.snoc_apply_zero, show (1 : Fin 2) = Fin.last 1 from rfl, Fin.snoc_last]
  apply Finset.sum_congr rfl
  intro i _
  let ev := ContinuousLinearMap.apply ℝ ℝ (d i)
  have h := (hf.fderiv_right (m := 1) (by norm_num)).differentiable (by simp) z
  change fderiv ℝ (ev ∘ fderiv ℝ f) z (b i) = _
  rw [(ev.hasFDerivAt.comp z h.hasFDerivAt).fderiv, ContinuousLinearMap.comp_apply]
  exact (hf.contDiffAt.isSymmSndFDerivAt (by simp)) (b i) (d i)

private theorem lap_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    (B : LinearMap.BilinForm ℝ E) (hB : B.Nondegenerate) (f : E → ℝ) (hf : ContDiff ℝ 2 f)
    (L : ℝ →L[ℝ] F) (x : E) :
    bilinFormLaplacian B hB (Module.finBasis ℝ E) (L ∘ f) x =
      L (bilinFormLaplacian B hB (Module.finBasis ℝ E) f x) := by
  simp only [bilinFormLaplacian, L.iteratedFDeriv_comp_left hf.contDiffAt le_rfl, map_sum]
  rfl

theorem rankOneCentralLaplacianTest_power (n : ℕ) (g : 𝓓(U, ℝ)) :
    rankOneCentralLaplacianTest C hC (normalCoordinatePowerTest n g) =
      normalCoordinatePowerTest n (rankOneCentralLaplacianTest C hC g) := by
  ext ⟨z, q⟩
  simp only [rankOneCentralLaplacianTest_apply, normalCoordinatePowerTest_apply]
  have hg : ContDiff ℝ 2 (fun x => g (x, q)) :=
    (g.contDiff.of_le (by simp)).comp (contDiff_id.prodMk contDiff_const)
  exact lap_comp C hC _ hg ((ContinuousLinearMap.mul ℝ ℝ).flip (q ^ n)) z

variable (A : (Z × V) ≃L[ℝ] E) (B : LinearMap.BilinForm ℝ E) (hB : B.Nondegenerate)
local notation "e" => rankOneNullOrbitChart A Ω
local notation "L" => bilinFormLaplacianTestCLM (Ω := Ω) B hB (Module.finBasis ℝ E)

private theorem lap_support (f : 𝓓(Ω, ℝ)) : tsupport (L f) ⊆ tsupport f := by
  refine closure_minimal ?_ (isClosed_tsupport _)
  intro x hx
  by_contra hn
  have hz : iteratedFDeriv ℝ 2 f x = 0 := image_eq_zero_of_notMem_tsupport
    (fun h => hn (tsupport_iteratedFDeriv_subset 2 h))
  exact hx (by simp [bilinFormLaplacianTestCLM_apply, bilinFormLaplacian, hz])

/-- The pointwise orthogonal splitting used for the weak equation. -/
def HasRankOneNullQuadraticSplitting (k : ℝ) : Prop :=
  ∀ (f : E → ℂ), ContDiff ℝ 2 f → ∀ (z : Z) (u v y : ℝ),
    bilinFormLaplacian B hB (Module.finBasis ℝ E) f (A (z, ![u,v,y])) =
      bilinFormLaplacian C hC (Module.finBasis ℝ Z) (fun w => f (A (w, ![u,v,y]))) z +
        k • rankOneNullWave (fun s t a => f (A (z, ![s,t,a]))) u v y

variable {k : ℝ} {D : 𝓓'(Ω, ℂ)} {S : 𝓓'(U, ℂ)}
  (hbox : productTestDomain U (openIntervalBox 2 l r) ≤ chartSource (rankOneNullOrbitChart A Ω))
  (hDS : ∀ g, jacobianNormalizedOpenChartDistribution (contDiffOn_rankOneNullOrbitChart A Ω)
    ((contDiff_rankOneNullOrbitChart_symm A Ω).contDiffOn) ((rankOneNullOrbitModel Z).trans A) hbox
    (rankOneNullOrbitChart_target_subset A Ω) D g = S (productFiberIntegralTest volume g))
  (η ζ : 𝓓(rankOneNullOrbitInterval l r, ℝ))

local notation "F" => rankOneNullProductTest A hbox η ζ
local notation "M" => rankOneCentralLaplacianTest C hC

omit [FiniteDimensional ℝ E] in
include hDS in
private theorem eval_box (f : 𝓓(Ω, ℝ)) (hf : tsupport f ⊆ e '' (W : Set P)) (t : 𝓓(U, ℝ))
    (ht : ∀ (z : Z) (q : ℝ), (z,q) ∈ U → ∀ g : 𝓓(W, ℝ),
      (∀ u ∈ Ioo l r, ∀ y ∈ Ioo l r,
        g ((z,q), ![u,y]) = f (e ((z,q), ![u,y])) * u⁻¹) →
      productFiberIntegralTest volume g (z,q) = t (z,q)) : D f = S t := by
  obtain ⟨g, hg, he⟩ := exists_rankOneNullJacobianTest A hbox f hf
  rw [← hg]
  refine (hDS g).trans (congrArg S ?_)
  ext ⟨z, q⟩
  by_cases hz : (z,q) ∈ U
  · apply ht z q hz g
    intro u hu y hy
    apply he
    exact mem_productTestDomain.mpr ⟨hz, mem_openIntervalBox.mpr (by
      intro i
      fin_cases i
      · exact hu
      · exact hy)⟩
  · exact (image_eq_zero_of_notMem_tsupport (fun h => hz
      ((productFiberIntegralTest volume g).tsupport_subset h))).trans
        (image_eq_zero_of_notMem_tsupport (fun h => hz (t.tsupport_subset h))).symm

omit [FiniteDimensional ℝ E] in
private theorem product_eval (g : 𝓓(U, ℝ)) (z : Z) (u v y : ℝ) :
    F g (A (z, ![u,v,y])) = η u * ζ y * g (z, rankOneNullQuadratic u v y) := by
  simp [rankOneNullProductTest_apply]

private theorem q_eval (q u y : ℝ) (hu : 0 < u) :
    rankOneNullQuadratic u ((q - y ^ 2) / u) y = q := by
  rw [rankOneNullQuadratic, mul_div_cancel₀ _ hu.ne', sub_add_cancel]

private theorem lap_diff (hs : HasRankOneNullQuadraticSplitting C hC A B hB k)
    (g : 𝓓(U, ℝ)) (z : Z) (q u y : ℝ) (hu : 0 < u) :
    ((L (F g) (e ((z,q), ![u,y])) : ℂ) - (F (M g) (e ((z,q), ![u,y])) : ℂ)) =
      (k : ℂ) * rankOneNullWave (fun s t w => (η s : ℂ) * (ζ w : ℂ) *
        (g (z, rankOneNullQuadratic s t w) : ℂ)) u ((q - y ^ 2) / u) y := by
  let v := (q - y ^ 2) / u
  let f := F g
  have hf : ContDiff ℝ 2 f := f.contDiff.of_le (by simp)
  have h := hs (Complex.ofRealCLM ∘ f) (Complex.ofRealCLM.contDiff.comp hf) z u v y
  rw [lap_comp B hB f hf Complex.ofRealCLM] at h
  have hw : (fun s t w => (Complex.ofRealCLM ∘ f) (A (z, ![s,t,w]))) =
      fun s t w => (η s : ℂ) * (ζ w : ℂ) * (g (z, rankOneNullQuadratic s t w) : ℂ) := by
    funext s t w
    simp [f, product_eval]
  let a := Complex.ofRealCLM.comp (ContinuousLinearMap.mul ℝ ℝ (η u * ζ y))
  have hc : (fun x => (Complex.ofRealCLM ∘ f) (A (x, ![u,v,y]))) = a ∘ (fun x => g (x, q)) := by
    funext x
    change Complex.ofRealCLM (F g (A (x, ![u,v,y]))) = Complex.ofRealCLM (η u * ζ y * g (x,q))
    rw [product_eval, q_eval q u y hu]
  have hg : ContDiff ℝ 2 (fun x => g (x, q)) :=
    (g.contDiff.of_le (by simp)).comp (contDiff_id.prodMk contDiff_const)
  rw [hw, hc, lap_comp C hC _ hg a, ← rankOneCentralLaplacianTest_apply, Complex.real_smul] at h
  change (L (F g) (A (z, ![u,v,y])) : ℂ) - (F (M g) (A (z, ![u,v,y])) : ℂ) = _
  rw [bilinFormLaplacianTestCLM_apply, product_eval, q_eval q u y hu]
  exact sub_eq_iff_eq_add'.mpr h

include hDS in
theorem eval_rankOneNullProductTest_laplacian_sub_central
    (hs : HasRankOneNullQuadraticSplitting C hC A B hB k)
    (hl : 0 < l) (hlr : l ≤ r) (hm : rankOneNullOrbitMass η ζ = 1) (g : 𝓓(U, ℝ)) :
    D (L (F g) - F (M g)) = S (k • rankOneRadialTransposeTest g) := by
  apply eval_box A hbox hDS
  · have hsupp : tsupport (L (F g) - F (M g) : 𝓓(Ω, ℝ)) ⊆
        tsupport (L (F g)) ∪ tsupport (F (M g)) := by
      refine closure_minimal ?_ ((isClosed_tsupport _).union (isClosed_tsupport _))
      intro x hx
      by_contra hn
      exact hx (by rw [sub_apply, image_eq_zero_of_notMem_tsupport (fun h => hn (.inl h)),
        image_eq_zero_of_notMem_tsupport (fun h => hn (.inr h)), sub_zero])
    exact hsupp.trans (union_subset ((lap_support B hB _).trans
      (tsupport_rankOneNullProductTest_subset A hbox η ζ g))
      (tsupport_rankOneNullProductTest_subset A hbox η ζ (M g)))
  intro z q _ t ht
  have hφ : ContDiff ℝ 2 (fun s => (g (z,s) : ℂ)) :=
    Complex.ofRealCLM.contDiff.comp ((g.contDiff.of_le (by simp)).comp
      (contDiff_const.prodMk contDiff_id))
  apply Complex.ofReal_injective
  rw [ofReal_productFiberIntegralTest_rankOneNullWave hl hlr η ζ _ hφ q (k : ℂ) (by
    intro u hu y hy
    rw [ht u hu y hy, sub_apply, Complex.ofReal_mul, Complex.ofReal_sub,
      lap_diff C hC A B hB hbox η ζ hs g z q u y (hl.trans hu.1), Complex.ofReal_inv]
    ring), hm, one_mul, smul_apply, smul_eq_mul, Complex.ofReal_mul,
      ofReal_rankOneRadialTransposeTest_apply]

/-- The potential averaged against the two profiles and the null orbit density. -/
def rankOneNullAveragePotential (Ω : Opens E) (p : E → ℝ) (x : Z × ℝ) : ℝ :=
  ∫ u in l..r, ∫ y in l..r, u⁻¹ * (η u * ζ y * p (rankOneNullOrbitChart A Ω (x, ![u,y])))

variable {p : E → ℝ} (hp : ContDiffOn ℝ ∞ p Ω)
local notation "Avg" => rankOneNullAveragePotential A η ζ Ω p

include hp in
private theorem exists_average_test (hl : 0 < l) (hlr : l ≤ r) (g : 𝓓(U, ℝ)) :
    ∃ t : 𝓓(W, ℝ), jacobianNormalizedOpenChartTestCLM (contDiffOn_rankOneNullOrbitChart A Ω)
      ((contDiff_rankOneNullOrbitChart_symm A Ω).contDiffOn) ((rankOneNullOrbitModel Z).trans A)
      hbox (rankOneNullOrbitChart_target_subset A Ω) t = localScalarMultiplierCLM hp (F g) ∧
      ∀ x ∈ U, productFiberIntegralTest volume t x = g x * Avg x := by
  have hs : tsupport (localScalarMultiplierCLM hp (F g)) ⊆ e '' (W : Set P) := by
    change tsupport (fun x => F g x * p x) ⊆ _
    exact tsupport_mul_subset_left.trans (tsupport_rankOneNullProductTest_subset A hbox η ζ g)
  obtain ⟨t, ht, he⟩ := exists_rankOneNullJacobianTest A hbox _ hs
  refine ⟨t, ht, ?_⟩
  rintro ⟨z, q⟩ hx
  apply Complex.ofReal_injective
  rw [ofReal_productFiberIntegralTest_rankOneNullOrbit_congr hlr
    (G := fun u y => ((g (z,q) * (u⁻¹ * (η u * ζ y * p (e ((z,q), ![u,y])))) : ℝ) : ℂ)) (by
      intro u hu y hy
      have hm : ((z,q), ![u,y]) ∈ W := mem_productTestDomain.mpr ⟨hx,
        mem_openIntervalBox.mpr (by intro i; fin_cases i; exact hu; exact hy)⟩
      rw [he _ hm, localScalarMultiplierCLM_apply]
      apply congrArg Complex.ofReal
      change F g (A (z, ![u, (q - y ^ 2) / u, y])) * p (e ((z,q), ![u,y])) * u⁻¹ = _
      rw [product_eval, q_eval q u y (hl.trans hu.1)]
      ring)]
  simp only [rankOneNullAveragePotential, intervalIntegral.integral_ofReal, intervalIntegral.integral_const_mul]

include hp hbox in
theorem contDiffOn_rankOneNullAveragePotential (hl : 0 < l) (hlr : l ≤ r) :
    ContDiffOn ℝ ∞ (Avg) U := by
  intro x hx
  obtain ⟨s, hs, hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (U.isOpen.mem_nhds hx)
  let b : ContDiffBump x := ⟨s / 2, s, half_pos hs, half_lt_self hs⟩
  let g : 𝓓(U, ℝ) := ⟨b, b.contDiff, b.hasCompactSupport, b.tsupport_eq ▸ hb⟩
  obtain ⟨t, _, ht⟩ := exists_average_test A hbox η ζ hp hl hlr g
  apply ContDiffAt.contDiffWithinAt
  apply (productFiberIntegralTest volume t).contDiff.contDiffAt.congr_of_eventuallyEq
  filter_upwards [U.isOpen.mem_nhds hx, b.eventuallyEq_one] with y hy hby
  rw [ht y hy, show g y = 1 from hby, one_mul]

include hDS hp in
theorem eval_rankOneNullProductTest_potential (hl : 0 < l) (hlr : l ≤ r) (g : 𝓓(U, ℝ)) :
    D (localScalarMultiplierCLM hp (F g)) =
      S (localScalarMultiplierCLM (contDiffOn_rankOneNullAveragePotential A hbox η ζ hp hl hlr) g) := by
  obtain ⟨t, he, ht⟩ := exists_average_test A hbox η ζ hp hl hlr g
  rw [← he]
  refine (hDS t).trans (congrArg S ?_)
  ext x
  rw [localScalarMultiplierCLM_apply]
  by_cases hx : x ∈ U
  · exact ht x hx
  · rw [image_eq_zero_of_notMem_tsupport (fun h => hx ((productFiberIntegralTest volume t).tsupport_subset h)),
      image_eq_zero_of_notMem_tsupport (fun h => hx (g.tsupport_subset h)), zero_mul]

omit [FiniteDimensional ℝ E] in
include hDS in
theorem eval_rankOneNullProductTest (hl : 0 < l) (hlr : l ≤ r)
    (hm : rankOneNullOrbitMass η ζ = 1) (g : 𝓓(U, ℝ)) : D (F g) = S g := by
  apply eval_box A hbox hDS _ (tsupport_rankOneNullProductTest_subset A hbox η ζ g)
  intro z q _ t ht
  apply Complex.ofReal_injective
  rw [ofReal_productFiberIntegralTest_rankOneNullOrbit_congr hlr
    (G := fun u y => (((u : ℂ)⁻¹ * (η u : ℂ)) * (ζ y : ℂ)) * (g (z,q) : ℂ)) (by
      intro u hu y hy
      rw [ht u hu y hy]
      change ((F g (A (z, ![u, (q - y ^ 2) / u, y])) * u⁻¹ : ℝ) : ℂ) = _
      rw [product_eval, q_eval q u y (hl.trans hu.1)]
      push_cast
      ring)]
  simp_rw [intervalIntegral.integral_mul_const, intervalIntegral.integral_const_mul]
  rw [intervalIntegral.integral_mul_const]
  change rankOneNullOrbitMass η ζ * _ = _
  rw [hm, one_mul]

include hDS hp in
/-- The eigenvalue passes to the quotient. The central operator and the averaged
potential both commute with multiplication by powers of the normal coordinate. -/
theorem rankOneNullQuadraticEquation (hs : HasRankOneNullQuadraticSplitting C hC A B hB k)
    (hl : 0 < l) (hlr : l < r) (ev : ℂ)
    (heq : ∀ f, D ((L - localScalarMultiplierCLM hp) f) = ev * D f) :
    ∃ (a : Z × ℝ → ℝ) (ha : ContDiffOn ℝ ∞ a U),
      let T : 𝓓(U, ℝ) →L[ℝ] 𝓓(U, ℝ) := M - localScalarMultiplierCLM ha
      (∀ n g, T (normalCoordinatePowerTest n g) = normalCoordinatePowerTest n (T g)) ∧
      ∀ g, S (k • rankOneRadialTransposeTest g + T g) = ev * S g := by
  obtain ⟨η, ζ, hm⟩ := exists_rankOneNullOrbitProfiles_mass_one hl hlr
  have ha := contDiffOn_rankOneNullAveragePotential A hbox η ζ hp hl hlr.le
  refine ⟨_, ha, ?_⟩
  intro T
  constructor
  · intro n g
    simp only [T, sub_apply, map_sub, rankOneCentralLaplacianTest_power]
    congr 1
    ext x
    simp only [normalCoordinatePowerTest_apply, localScalarMultiplierCLM_apply]
    ring
  intro g
  have h := heq (rankOneNullProductTest A hbox η ζ g)
  have hd := eval_rankOneNullProductTest_laplacian_sub_central C hC A B hB hbox hDS η ζ hs hl hlr.le hm g
  rw [map_sub, eval_rankOneNullProductTest A hbox hDS η ζ hl hlr.le hm] at hd
  rw [sub_apply, map_sub, eval_rankOneNullProductTest A hbox hDS η ζ hl hlr.le hm,
    eval_rankOneNullProductTest_potential A hbox hDS η ζ hp hl hlr.le] at h
  rw [map_add, ← hd, show T g = M g - localScalarMultiplierCLM ha g from rfl, map_sub, ← h]
  ring

end Langlands.Archimedean
