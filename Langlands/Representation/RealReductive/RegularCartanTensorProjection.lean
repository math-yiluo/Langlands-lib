import Langlands.Representation.RealReductive.LimitLocalTraceDensity
import Langlands.Representation.RealReductive.RegularCartanRadialExpansion

/-! # Central projection of a tensor character on a regular Cartan slice -/

noncomputable section

open Filter Set Langlands.Algebra Langlands.Algebra.HarishChandra Langlands.Archimedean
  Langlands.Geometry.Manifold Langlands.Analysis Langlands.Analysis.SmoothCartesianGerm
open scoped BigOperators Classical ContDiff Manifold TensorProduct Topology

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w i j

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G) {𝔱 : LieSubalgebra ℝ R.lieAlgebra}

private local instance : NormedRing A := moduleNormedRing A
private local instance : NormedAlgebra ℝ A := moduleNormedAlgebra A
private local instance : CompleteSpace A := moduleNormedRing_completeSpace A
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

local notation "I" => 𝓘(ℝ, R.lieAlgebra)
local notation "H" => R.cartanSliceSubalgebra 𝔱

/-- The chart's highest-weight character transported back to the ambient center. -/
def cartanSliceHighestWeightCharacter (h𝔱 : R.IsCartanSubalgebra 𝔱)
    {X₀ : H} (B : SortedWeightBasis H X₀) (ν : H →ₗ[ℂ] ℂ) :
    R.envelopingCenter →ₐ[ℂ] ℂ :=
  (B.highestWeightCharacter (R.isSplitCartan_cartanSliceSubalgebra 𝔱 h𝔱).isLieAbelian ν).comp
    (LieEnvelopingEquiv.center R.expChartEnvelopingEquiv).toAlgHom

theorem cartanSliceHighestWeightCharacter_eq_verma (h𝔱 : R.IsCartanSubalgebra 𝔱)
    {X₀ : H} (hX : IsRealRegular H X₀) (B : SortedWeightBasis H X₀)
    (ν : H →ₗ[ℂ] ℂ) (z : R.envelopingCenter) :
    R.cartanSliceHighestWeightCharacter h𝔱 B ν z =
      highestWeightVermaCentralCharacter (R.isSplitCartan_cartanSliceSubalgebra 𝔱 h𝔱)
        hX ν (LieEnvelopingEquiv.center R.expChartEnvelopingEquiv z) := by
  let hC := R.isSplitCartan_cartanSliceSubalgebra 𝔱 h𝔱
  obtain ⟨V, _, _, π, a, -, ha, hkill, hweight, -⟩ :=
    B.exists_highestWeightModule hC.isLieAbelian ν
  exact smul_left_injective ℂ ha
    ((B.lift_apply_eq_highestWeightCharacter_smul hC.isLieAbelian ν π a hkill hweight
      (LieEnvelopingEquiv.center R.expChartEnvelopingEquiv z)).symm.trans
      (highestWeightVector_center hC hX ν π a hkill hweight
        (LieEnvelopingEquiv.center R.expChartEnvelopingEquiv z)))

private theorem chartEnvelopingHom_apply_eq (z : UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra) :
    R.chartEnvelopingHom z = R.expChartEnvelopingEquiv z := by
  have h : R.chartEnvelopingHom = R.expChartEnvelopingEquiv.toAlgHom := by
    apply UniversalEnvelopingAlgebra.hom_ext
    apply LieHom.ext
    intro X
    induction X using TensorProduct.inductionOn with
    | tmul c X =>
      change R.chartEnvelopingHom (UniversalEnvelopingAlgebra.ι ℂ (c ⊗ₜ[ℝ] X)) =
        R.expChartEnvelopingEquiv (UniversalEnvelopingAlgebra.ι ℂ (c ⊗ₜ[ℝ] X))
      rw [R.expChartEnvelopingEquiv_ι_tmul, RealReductiveGroup.chartEnvelopingHom,
        UniversalEnvelopingAlgebra.lift_ι_apply, LieHom.comp_apply]
      rfl
    | add X Y hX hY => simp only [map_add, hX, hY]
  exact DFunLike.congr_fun h z

variable {F : HilbertRepresentation.{v, w} G} [FiniteDimensional ℂ F.Space]

omit [IsTopologicalGroup G] in
private theorem trace_finiteDimensionalMatrix_conj (x y : G) :
    Matrix.trace (F.finiteDimensionalMatrix (y * x * y⁻¹)) =
      Matrix.trace (F.finiteDimensionalMatrix x) := by
  rw [mul_assoc, map_mul, Matrix.trace_mul_comm, ← map_mul]
  simp [mul_assoc]

private theorem trace_finiteDimensionalMatrix_mul_cartanSlice
    {K : Type j} [Fintype K] (b : Module.Basis K ℂ F.Space) (wt : K → 𝔱 →ₗ[ℝ] ℂ)
    (hwt : ∀ (y : 𝔱) i, F.action (R.cartanSlice 𝔱 y) (b i) = Complex.exp (wt i y) • b i)
    (g : G) (y : 𝔱) :
    Matrix.trace (F.finiteDimensionalMatrix (g * R.cartanSlice 𝔱 y)) =
      ∑ i, b.coord i (F.action g (b i)) * Complex.exp (wt i y) := by
  change Matrix.trace (LinearMap.toMatrix (stdOrthonormalBasis ℂ F.Space).toBasis
    (stdOrthonormalBasis ℂ F.Space).toBasis (F.action (g * R.cartanSlice 𝔱 y)).toLinearMap) = _
  rw [← LinearMap.trace_eq_matrix_trace, LinearMap.trace_eq_matrix_trace ℂ b]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, map_mul,
    ContinuousLinearMap.coe_coe, mul_apply_eq_comp, hwt, map_smul,
    Finsupp.smul_apply, smul_eq_mul, Module.Basis.coord_apply, mul_comm]

set_option maxHeartbeats 1400000 in
/-- On a regular Cartan slice, central projection retains the products of a
numerator term and a finite weight whose combined highest weight has the selected character. -/
theorem mul_cartanSliceDenominator_of_isLocalTensorCharacterDerivative
    (h₀ : R.zeroGroup = ⊤) (h𝔱 : R.IsCartanSubalgebra 𝔱) {X₀ : H}
    (hX : IsRealRegular H X₀) (B : SortedWeightBasis H X₀) {g : G} (hg : R.IsRegular g)
    (hfix : ∀ Y ∈ 𝔱, R.adjoint g Y = Y)
    {θ : R.zeroGroup → ℂ} {Θ : G → ℂ} {z : R.envelopingCenter}
    (hderiv : IsLocalTensorCharacterDerivative F θ z Θ)
    (hclass : IsConjugationInvariantNear (θ ∘ (R.fullSliceEquiv h₀).symm) g)
    {J : Type i} [Fintype J] (ν : J → H →ₗ[ℂ] ℂ) (κ : J → ℂ)
    (hexp : ∀ᶠ y in 𝓝 (0 : 𝔱), θ ((R.fullSliceEquiv h₀).symm (g * R.cartanSlice 𝔱 y)) =
      ∑ j, geometricExponential ((ν j).comp (R.cartanSliceEquiv 𝔱).toLinearEquiv.toLinearMap)
        (cartanSliceRootForm B (R.cartanSliceEquiv 𝔱).toLinearEquiv)
        (fun i => R.cartanSliceAdjointEigenvalue B g i) (κ j) y)
    {K : Type j} [Fintype K] (b : Module.Basis K ℂ F.Space) (wt : K → 𝔱 →ₗ[ℝ] ℂ)
    (hwt : ∀ (y : 𝔱) i, F.action (R.cartanSlice 𝔱 y) (b i) = Complex.exp (wt i y) • b i)
    (ζ : R.envelopingCenter →ₐ[ℂ] ℂ) (hz : ζ z = 1)
    (hselect : ∀ j i, R.cartanSliceHighestWeightCharacter h𝔱 B (ν j + R.cartanSliceForm 𝔱 (wt i)) ≠ ζ →
      R.cartanSliceHighestWeightCharacter h𝔱 B (ν j + R.cartanSliceForm 𝔱 (wt i)) z = 0) :
    Θ g * (∏ i : B.NegativeLetterIndex, (1 - R.cartanSliceAdjointEigenvalue B g i)) =
      ∑ p : J × K, if R.cartanSliceHighestWeightCharacter h𝔱 B
        (ν p.1 + R.cartanSliceForm 𝔱 (wt p.2)) = ζ
        then κ p.1 * b.coord p.2 (F.action g (b p.2)) else 0 := by
  obtain ⟨U, hgU, _, f, hq, heval⟩ := hderiv g hg
  let e := R.fullSliceEquiv h₀
  have hq' (x : G) (hx : x ∈ U) :
      f.val x = θ (e.symm x) * Matrix.trace (F.finiteDimensionalMatrix x) := hq (e.symm x) hx
  have hf : IsConjugationInvariantNear (f : G → ℂ) g := by
    obtain ⟨V, hV, hgV, hc⟩ := hclass
    refine ⟨(U : Set G) ∩ V, U.isOpen.inter hV, ⟨hgU, hgV⟩, fun x y hx hy => ?_⟩
    rw [hq' (y * x * y⁻¹) hy.1, hq' x hx.1, trace_finiteDimensionalMatrix_conj]
    exact congrArg (· * Matrix.trace (F.finiteDimensionalMatrix x)) (hc x y hx.2 hy.2)
  let η (p : J × K) := ν p.1 + R.cartanSliceForm 𝔱 (wt p.2)
  let coeff (p : J × K) := κ p.1 * b.coord p.2 (F.action g (b p.2))
  let T (y : 𝔱) := g * R.cartanSlice 𝔱 y
  have hT : Continuous T := continuous_const.mul (R.contMDiff_cartanSlice 𝔱).continuous
  have hT₀ : Tendsto T (𝓝 (0 : 𝔱)) (𝓝 g) := by
    simpa only [T, R.cartanSlice_zero, mul_one] using (hT.continuousAt (x := (0 : 𝔱))).tendsto
  have hTU : ∀ᶠ y in 𝓝 (0 : 𝔱), T y ∈ U := hT₀.eventually (U.isOpen.mem_nhds hgU)
  have hexp' : ∀ᶠ y in 𝓝 (0 : 𝔱), f.val (T y) =
      ∑ p : J × K, geometricExponential ((η p).comp (R.cartanSliceEquiv 𝔱).toLinearEquiv.toLinearMap)
        (cartanSliceRootForm B (R.cartanSliceEquiv 𝔱).toLinearEquiv)
        (fun i => R.cartanSliceAdjointEigenvalue B g i) (coeff p) y := by
    filter_upwards [hTU, hexp] with y hy hey
    rw [hq' _ hy, hey, R.trace_finiteDimensionalMatrix_mul_cartanSlice b wt hwt, Fintype.sum_prod_type,
      Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [geometricExponential, η, coeff, LinearMap.comp_apply, LinearMap.add_apply,
      LinearEquiv.coe_coe, LieEquiv.coe_toLinearEquiv, cartanSliceForm_apply_equiv,
      LinearMap.liftBaseChange_tmul, one_smul, Complex.exp_add]
    ring
  have hr := R.rightEnvelopingEvaluation_mul_cartanSliceDenominator h𝔱 hX B g hg hfix
    f hf η coeff hexp' z
  have hv := heval hgU
  change Θ g = (rightRegularTestEnvelopingAction (R.chartEnvelopingHom z.val) f).val g at hv
  rw [R.chartEnvelopingHom_apply_eq] at hv
  change Θ g = rightEnvelopingEvaluation g f (R.expChartEnvelopingEquiv z.val) at hv
  simp only [← hv, ← R.cartanSliceHighestWeightCharacter_eq_verma h𝔱 hX B] at hr
  refine hr.trans (Finset.sum_congr rfl fun p _ => ?_)
  change (R.cartanSliceHighestWeightCharacter h𝔱 B (η p) z) * coeff p =
    if R.cartanSliceHighestWeightCharacter h𝔱 B (η p) = ζ then coeff p else 0
  split_ifs with h
  · rw [h, hz, one_mul]
  · rw [hselect p.1 p.2 h, zero_mul]

end Langlands.RealReductive.RealReductiveGroup
