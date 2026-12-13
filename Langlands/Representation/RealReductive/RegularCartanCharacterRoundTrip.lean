import Langlands.Representation.Archimedean.CartanCharacterRoundTrip
import Langlands.Representation.RealReductive.RegularCartanOrbitProjection
import Langlands.Representation.RealReductive.RegularCartanNumerator

/-! # The translation round trip at a regular element fixing a Cartan -/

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
local notation "e" => LieEquiv.toLinearEquiv (R.cartanSliceEquiv 𝔱)
local notation "Zmap" => LieEnvelopingEquiv.center R.expChartEnvelopingEquiv
local notation "W" => rootReflectionGroup H
local notation "N" => Fintype.card W

theorem chartEnvelopingHom_eq_expChartEnvelopingEquiv (z : UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra) :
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
  {K : Type i} [Fintype K]

/-- The trace of the finite factor on the translated exponential slice, in
coordinates on the complex Cartan. -/
def HasCartanSliceTraceSum (F : HilbertRepresentation.{v, w} G) [FiniteDimensional ℂ F.Space]
    (g : G) (μ : K → H →ₗ[ℂ] ℂ) (c : K → ℂ) : Prop :=
  ∀ y : 𝔱, Matrix.trace (F.finiteDimensionalMatrix (g * R.cartanSlice 𝔱 y)) =
    ∑ i, c i * Complex.exp (μ i (e (1 ⊗ₜ[ℝ] y)))

theorem hasCartanSliceTraceSum_of_weightBasis (g : G) (μ : K → H →ₗ[ℂ] ℂ)
    (b : Module.Basis K ℂ F.Space)
    (hwt : ∀ (y : 𝔱) i, F.action (R.cartanSlice 𝔱 y) (b i) =
      Complex.exp (μ i (e (1 ⊗ₜ[ℝ] y))) • b i) :
    R.HasCartanSliceTraceSum F g μ (fun i => b.coord i (F.action g (b i))) := by
  intro y
  change Matrix.trace (LinearMap.toMatrix (stdOrthonormalBasis ℂ F.Space).toBasis
    (stdOrthonormalBasis ℂ F.Space).toBasis (F.action (g * R.cartanSlice 𝔱 y)).toLinearMap) = _
  rw [← LinearMap.trace_eq_matrix_trace, LinearMap.trace_eq_matrix_trace ℂ b]
  simp only [Matrix.trace, Matrix.diag_apply, LinearMap.toMatrix_apply, map_mul,
    ContinuousLinearMap.coe_coe, mul_apply_eq_comp, hwt, map_smul,
    Finsupp.smul_apply, smul_eq_mul, Module.Basis.coord_apply, mul_comm]

set_option maxHeartbeats 600000 in
/-- On the full slice, the local tensor derivative supplies the translated
representatives in Cartan coordinates. -/
theorem isCartanCharacterTranslation_of_localTensorDerivative
    (h₀ : R.zeroGroup = ⊤) {g : G} {V : Set 𝔱}
    (hreg : ∀ x ∈ V, R.IsRegular (g * R.cartanSlice 𝔱 x))
    {μ : K → H →ₗ[ℂ] ℂ} {c : K → ℂ} (ht : R.HasCartanSliceTraceSum F g μ c)
    {Θ Θ' : G → ℂ} {z : R.envelopingCenter}
    (hderiv : IsLocalTensorCharacterDerivative F (fun y : R.zeroGroup => Θ y) z Θ')
    (hclass : ∀ y : G, R.IsRegular y → IsConjugationInvariantNear Θ y) :
    IsCartanCharacterTranslation (R.cartanSlice 𝔱) e g V μ c (Zmap z) Θ Θ' := by
  intro x hx
  let s : 𝔱 → G := fun y => g * R.cartanSlice 𝔱 y
  obtain ⟨U, hU, _, f, hq, heval⟩ := hderiv (s x) (hreg x hx)
  have hq' (y : G) (hy : y ∈ U) :
      f.val y = Θ y * Matrix.trace (F.finiteDimensionalMatrix y) :=
    hq ((R.fullSliceEquiv h₀).symm y) hy
  refine ⟨f, ?_, ?_, ?_⟩
  · have hs : Continuous s := continuous_const.mul (R.contMDiff_cartanSlice 𝔱).continuous
    filter_upwards [(hs.tendsto x).eventually (U.isOpen.mem_nhds hU)] with y hy
    exact (hq' _ hy).trans (congrArg (Θ (s y) * ·) (ht y))
  · obtain ⟨U', hU', hx', hc⟩ := hclass _ (hreg x hx)
    refine ⟨(U : Set G) ∩ U', U.isOpen.inter hU', ⟨hU, hx'⟩, fun y t hy ht' => ?_⟩
    rw [hq' (t * y * t⁻¹) ht'.1, hq' y hy.1, hc y t hy.2 ht'.2, mul_assoc, map_mul,
      Matrix.trace_mul_comm, ← map_mul]
    simp [mul_assoc]
  · have hv := heval hU
    change Θ' (s x) = (rightRegularTestEnvelopingAction (R.chartEnvelopingHom z.val) f).val (s x) at hv
    rw [R.chartEnvelopingHom_eq_expChartEnvelopingEquiv] at hv
    exact hv.symm

variable [T2Space G]

/-- The central equations supply locally invariant representatives of the character. -/
theorem isConjugationInvariantNear_of_regularEigenfunctionGerms
    (hR : R.IsInnerType) {Θ : G → ℂ} {ξ : R.envelopingCenter →ₐ[ℂ] ℂ}
    (hΘ : HasRegularEigenfunctionGerms Θ (R.expChartCentralCharacter ξ))
    (g : G) (hg : R.IsRegular g) : IsConjugationInvariantNear Θ g := by
  obtain ⟨f, hf, ⟨U, hU, hgU, hc⟩, _⟩ := hΘ g (R.isHarishChandraRegular_of_isRegular hR hg)
  obtain ⟨V, hV, hVo, hgV⟩ := mem_nhds_iff.mp hf
  refine ⟨U ∩ V, hU.inter hVo, ⟨hgU, hgV⟩, fun x y hx hy => ?_⟩
  exact (hV hy.2).symm.trans ((hc x y hx.1 hy.1).trans (hV hx.2))

set_option maxHeartbeats 2200000 in
/-- For a regular group element fixing the given Cartan, the two full-slice
local tensor derivatives give the stabilizer multiple of the original character. -/
theorem localTensorCharacterDerivative_roundTrip [Fintype W]
    (h₀ : R.zeroGroup = ⊤) (hR : R.IsInnerType) (h𝔱 : R.IsCartanSubalgebra 𝔱)
    {X : H} (hX : IsRealRegular H X) (B : SortedWeightBasis H X) (C : WeightBasis H)
    {g : G} (hg : R.IsRegular g) (hfix : ∀ Y ∈ 𝔱, R.adjoint g Y = Y)
    (Λ₀ Λ₁ : H →ₗ[ℂ] ℂ) (μ : K → H →ₗ[ℂ] ℂ)
    (hreg : Function.Injective fun w : W => w.val Λ₁) (h : IsUniqueWallShift W Λ₀ Λ₁ μ)
    {D : HilbertRepresentation.{v, j} G} [FiniteDimensional ℂ D.Space]
    (c d : K → ℂ) (hcd : ∀ (w : W) i, w.val Λ₁ + μ i = w.val Λ₀ → c i * d i = 1)
    (htD : R.HasCartanSliceTraceSum D g (-μ) c) (htF : R.HasCartanSliceTraceSum F g μ d)
    (p q : R.envelopingCenter)
    (hp : ∀ (α : H →ₗ[ℂ] ℂ), (∃ t : W, t.val α = Λ₀) →
      ∀ i, R.cartanSliceParameterCharacter h𝔱 (α - μ i) p =
        if ∃ s : W, s.val (α - μ i) = Λ₁ then 1 else 0)
    (hq : ∀ (α : H →ₗ[ℂ] ℂ), (∃ t : W, t.val α = Λ₀) →
      ∀ i j, R.cartanSliceParameterCharacter h𝔱 (α - μ i + μ j) q =
        if ∃ t : W, t.val (α - μ i + μ j) = Λ₀ then 1 else 0)
    {Θ Θ' Θ'' : G → ℂ}
    (hΘ : HasRegularEigenfunctionGerms Θ
      (R.expChartCentralCharacter (R.cartanSliceParameterCharacter h𝔱 Λ₀)))
    (hclass : ∀ y : G, R.IsRegular y → IsConjugationInvariantNear Θ' y)
    (hup : IsLocalTensorCharacterDerivative D (fun y : R.zeroGroup => Θ y)
      (cartanPrimaryProjector N p) Θ')
    (hdown : IsLocalTensorCharacterDerivative F (fun y : R.zeroGroup => Θ' y)
      (cartanPrimaryProjector N q) Θ'') :
    Θ'' g = ((Finset.univ.filter fun w : W => w.val Λ₀ = Λ₀).card : ℂ) * Θ g := by
  obtain ⟨V, hV, hVo, hV₀⟩ := mem_nhds_iff.mp (R.eventually_isRegular_mul_cartanSlice 𝔱 hg)
  have hv : ∀ x ∈ V, R.IsRegular (g * R.cartanSlice 𝔱 x) := fun _ hx => hV hx
  obtain ⟨a, _, ha, hH, hw⟩ := R.exists_cartanSliceTwist_of_regular 𝔱 B h𝔱 g
    (R.complexGroupAdjoint_fixes_cartanSliceSubalgebra hfix) hv
  have hc : IsRegularCartanChart B (R.cartanSlice 𝔱) e g a V :=
    ⟨R.contMDiff_cartanSlice 𝔱, R.cartanSlice_zero 𝔱, R.cartanSlice_add 𝔱 h𝔱,
      R.baseChange_sliceTangent_cartanSlice 𝔱, ha, fun x _ => hH x, fun x _ => hw x⟩
  have hu := R.isCartanCharacterTranslation_of_localTensorDerivative h₀ hv htD hup
    (R.isConjugationInvariantNear_of_regularEigenfunctionGerms hR hΘ)
  have hd := R.isCartanCharacterTranslation_of_localTensorDerivative h₀ hv htF hdown hclass
  erw [map_cartanPrimaryProjector Zmap N p] at hu
  erw [map_cartanPrimaryProjector Zmap N q] at hd
  have he := hc.character_roundTrip (R.isSplitCartan_cartanSliceSubalgebra 𝔱 h𝔱) hX C hVo
    Λ₀ Λ₁ μ hreg h c d hcd (Zmap p) (Zmap q) hp hq Θ Θ' Θ''
  have hzero : g * R.cartanSlice 𝔱 0 = g := by rw [R.cartanSlice_zero, mul_one]
  suffices hh : Θ'' (g * R.cartanSlice 𝔱 0) =
      ((Finset.univ.filter fun w : W => w.val Λ₀ = Λ₀).card : ℂ) * Θ (g * R.cartanSlice 𝔱 0) by
    exact (congrArg Θ'' hzero.symm).trans (hh.trans (congrArg (_ * ·) (congrArg Θ hzero)))
  refine he ?_ hu hd 0 hV₀
  intro x hx
  obtain ⟨f, hf, hinv, hcentral⟩ := hΘ _ (R.isHarishChandraRegular_of_isRegular hR (hv x hx))
  refine ⟨f, hf, hinv, fun z => ?_⟩
  rw [hcentral z]
  exact congrArg (fun t => highestWeightParameterCharacter
    (R.isSplitCartan_cartanSliceSubalgebra 𝔱 h𝔱) Λ₀ t * f.val (g * R.cartanSlice 𝔱 x))
    ((Zmap).apply_symm_apply z)

end Langlands.RealReductive.RealReductiveGroup
