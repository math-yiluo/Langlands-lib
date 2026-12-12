import Langlands.Representation.Archimedean.CartanRadialDistribution
import Langlands.Representation.RealReductive.CartanRootTransport
import Langlands.Representation.RealReductive.CompactCartanSliceRoots
import Langlands.Representation.RealReductive.RealReductiveHarishChandraClass

/-! # The Weyl orbit expansion in exponential coordinates of a real Cartan -/

set_option autoImplicit false

noncomputable section

open LieModule Langlands.Algebra Langlands.Algebra.HarishChandra Langlands.Analysis
  Langlands.Archimedean Langlands.Geometry.Manifold Langlands.LinearLieGroup MeasureTheory
open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup 𝔸 G)

private local instance : NormedRing 𝔸 := moduleNormedRing 𝔸
private local instance : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
private local instance : CompleteSpace 𝔸 := moduleNormedRing_completeSpace 𝔸
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

local notation "I" => 𝓘(ℝ, R.lieAlgebra)
local notation "𝔤ₘ" => ComplexGroupLieAlgebra I G
local notation "e𝔤" => LieEnvelopingEquiv.complex R.expChartLieEquiv

variable (𝔱 : LieSubalgebra ℝ R.lieAlgebra)

local notation "H" => R.cartanSliceSubalgebra 𝔱
local notation "e" => LieEquiv.toLinearEquiv (R.cartanSliceEquiv 𝔱)

/-- Restriction of a complex Cartan form to the real directions in the slice. -/
def cartanSliceRestrictForm (ψ : H →ₗ[ℂ] ℂ) : 𝔱 →ₗ[ℝ] ℂ :=
  ((ψ.comp (e).toLinearMap).restrictScalars ℝ).comp (TensorProduct.mk ℝ ℂ 𝔱 1)

private def chartAdjoint (g : G) : 𝔤ₘ ≃ₗ⁅ℂ⁆ 𝔤ₘ :=
  (e𝔤).symm.trans ((R.complexAdjoint g).trans e𝔤)

private theorem chartAdjoint_apply (g : G) (v : 𝔤ₘ) :
    R.chartAdjoint g v = complexGroupAdjoint I g v := by
  change e𝔤 (R.complexAdjoint g ((e𝔤).symm v)) = _
  rw [← R.complexGroupAdjoint_apply_transport, LieEquiv.apply_symm_apply]

private theorem chartAdjoint_mul_apply (g h : G) (v : 𝔤ₘ) :
    R.chartAdjoint (g * h) v = R.chartAdjoint g (R.chartAdjoint h v) := by
  change e𝔤 (R.complexAdjoint (g * h) ((e𝔤).symm v)) =
    e𝔤 (R.complexAdjoint g ((e𝔤).symm (e𝔤 (R.complexAdjoint h ((e𝔤).symm v)))))
  rw [LieEquiv.symm_apply_apply, complexAdjoint_mul_apply]

/-- Centralizing the real Cartan fixes its complexification in the chart. -/
theorem complexGroupAdjoint_fix_cartanSliceSubalgebra_of_adjoint_eq (g : G)
    (hg : ∀ y : 𝔱, R.adjoint g y = y) (h : H) :
    complexGroupAdjoint I g (h : 𝔤ₘ) = h := by
  let j := (H).toSubmodule.subtype.comp (e).toLinearMap
  have hj : (complexGroupAdjoint I g).comp j = j := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro c y
    change complexGroupAdjoint I g (e𝔤 (c ⊗ₜ[ℝ] (y : R.lieAlgebra))) =
      e𝔤 (c ⊗ₜ[ℝ] (y : R.lieAlgebra))
    rw [R.complexGroupAdjoint_apply_transport, R.complexAdjoint_tmul, hg]
  obtain ⟨x, rfl⟩ := (e).surjective h
  exact LinearMap.congr_fun hj x

private theorem chartAdjoint_cartanSlice_weight (x : 𝔱) {ψ : H →ₗ[ℂ] ℂ} {v : 𝔤ₘ}
    (hv : v ∈ LieModule.weightSpace 𝔤ₘ ⇑ψ) :
    R.chartAdjoint (R.cartanSlice 𝔱 x) v =
      Complex.exp (R.cartanSliceRestrictForm 𝔱 ψ x) • v := by
  have hr : (e𝔤).symm v ∈ R.cartanRootSpace 𝔱 (R.cartanSliceRestrictForm 𝔱 ψ) := by
    rw [R.mem_cartanRootSpace]
    intro y
    apply (e𝔤).injective
    change e𝔤 ⁅(1 : ℂ) ⊗ₜ[ℝ] (y : R.lieAlgebra), (e𝔤).symm v⁆ =
      e𝔤 (R.cartanSliceRestrictForm 𝔱 ψ y • (e𝔤).symm v)
    rw [LieEquiv.map_lie, LieEquiv.apply_symm_apply, map_smul, LieEquiv.apply_symm_apply]
    exact (LieModule.mem_weightSpace _ _).mp hv (e (1 ⊗ₜ[ℝ] y))
  change e𝔤 (R.complexAdjoint (R.exp (x : R.lieAlgebra)) ((e𝔤).symm v)) = _
  rw [complexAdjoint_exp_eq_weight_smul x hr, map_smul, LieEquiv.apply_symm_apply]

private theorem mem_cartanSliceSubalgebra_of_fixed {g : G} (h𝔱 : R.IsCartanSubalgebra 𝔱)
    (hg : R.IsRegular g) (hfix : ∀ h : H, R.chartAdjoint g (h : 𝔤ₘ) = h)
    {v : 𝔤ₘ} (hv : R.chartAdjoint g v = v) : v ∈ H := by
  have hcartan : 𝔱 = R.fixedSubalgebra g :=
    eq_fixedSubalgebra_of_isRegular_of_le hg h𝔱 (fun Y hY => by
      apply R.mem_fixedSubalgebra.mpr
      have h := hfix (e (1 ⊗ₜ[ℝ] (⟨Y, hY⟩ : 𝔱)))
      change e𝔤 (R.complexAdjoint g ((1 : ℂ) ⊗ₜ[ℝ] Y)) =
        e𝔤 ((1 : ℂ) ⊗ₜ[ℝ] Y) at h
      rw [R.complexAdjoint_tmul] at h
      simpa using congrArg (R.complexLieAlgebraCoefficient Complex.reLm) ((e𝔤).injective h))
  have hf : R.complexAdjoint g ((e𝔤).symm v) = (e𝔤).symm v :=
    (e𝔤).injective (hv.trans ((e𝔤).apply_symm_apply v).symm)
  obtain ⟨y, z, hyz⟩ := R.exists_eq_one_tmul_add_I_tmul ((e𝔤).symm v)
  rw [hyz] at hf
  have hy : y ∈ 𝔱 := hcartan.symm ▸ (R.mem_fixedSubalgebra.mpr (by
    simpa using congrArg (R.complexLieAlgebraCoefficient Complex.reLm) hf))
  have hz : z ∈ 𝔱 := hcartan.symm ▸ (R.mem_fixedSubalgebra.mpr (by
    simpa using congrArg (R.complexLieAlgebraCoefficient Complex.imLm) hf))
  change v ∈ (R.complexCartanSubalgebra 𝔱).map (e𝔤).toLieHom
  rw [LieSubalgebra.mem_map]
  refine ⟨(e𝔤).symm v, ?_, (e𝔤).apply_symm_apply v⟩
  exact ⟨(1 : ℂ) ⊗ₜ[ℝ] (⟨y, hy⟩ : 𝔱) + Complex.I ⊗ₜ[ℝ] (⟨z, hz⟩ : 𝔱), by
    rw [map_add]
    exact hyz.symm⟩

variable {X : R.cartanSliceSubalgebra 𝔱} (B : SortedWeightBasis (R.cartanSliceSubalgebra 𝔱) X)

private theorem exists_chartAdjoint_eigenvalues (b : G)
    (hfix : ∀ h : H, R.chartAdjoint b (h : 𝔤ₘ) = h) :
    ∃ a : Fin B.n → ℂ, ∀ i, R.chartAdjoint b (B.b i) = a i • B.b i := by
  have h (i : Fin B.n) : ∃ c : ℂ, R.chartAdjoint b (B.b i) = c • B.b i := by
    by_cases hzero : realWeight B.w X i = 0
    · exact ⟨1, by simpa only [one_smul] using hfix ⟨B.b i, (B.zero i hzero).1⟩⟩
    let v := R.chartAdjoint b (B.b i)
    have hv : v ∈ LieModule.weightSpace 𝔤ₘ (B.w i) := by
      rw [LieModule.mem_weightSpace]
      intro y
      change ⁅(y : 𝔤ₘ), R.chartAdjoint b (B.b i)⁆ = B.w i y • R.chartAdjoint b (B.b i)
      rw [← map_smul, ← B.lie_eq, LieEquiv.map_lie, hfix]
    refine ⟨B.b.repr v i, ?_⟩
    apply B.b.repr.injective
    ext j
    by_cases hij : i = j
    · subst j
      simp [v]
    have hne : B.w i ≠ 0 := fun hw => hzero ((B.realWeight_eq_zero_iff i).mpr hw)
    have hj : B.b.repr v j = 0 := by
      by_contra hcoord
      exact hij (B.line i j hne (weight_eq_of_basis_repr_ne_zero B.b B.w B.mem hv hcoord).symm)
    simpa [hij] using hj
  choose a ha using h
  exact ⟨a, ha⟩

/-- The adjoint data of the translated Cartan slice follow from centralizing its Cartan
at the base point and from regularity on the chamber. -/
theorem exists_cartanSliceTwist_of_regular (h𝔱 : R.IsCartanSubalgebra 𝔱)
    (b : G) (hb : ∀ h : H, complexGroupAdjoint I b (h : 𝔤ₘ) = h) {V : Set 𝔱}
    (hreg : ∀ x ∈ V, R.IsRegular (b * R.cartanSlice 𝔱 x)) :
    ∃ a : Fin B.n → ℂ,
      (∀ i, complexGroupAdjoint I b (B.b i) = a i • B.b i) ∧
      (∀ x ∈ V, ∀ i, cartanSliceTwist B e a x i = 1 → realWeight B.w X i = 0) ∧
      (∀ x : 𝔱, ∀ h : H, complexGroupAdjoint I (b * R.cartanSlice 𝔱 x) (h : 𝔤ₘ) = h) ∧
      ∀ x : 𝔱, ∀ i, complexGroupAdjoint I (b * R.cartanSlice 𝔱 x) (B.b i) =
        cartanSliceTwist B e a x i • B.b i := by
  have hb' (h : H) : R.chartAdjoint b (h : 𝔤ₘ) = h := (R.chartAdjoint_apply b h).trans (hb h)
  obtain ⟨a, ha⟩ := R.exists_chartAdjoint_eigenvalues 𝔱 B b hb'
  have hH (x : 𝔱) (h : H) : R.chartAdjoint (b * R.cartanSlice 𝔱 x) (h : 𝔤ₘ) = h := by
    rw [R.chartAdjoint_mul_apply, R.chartAdjoint_apply (R.cartanSlice 𝔱 x),
      complexGroupAdjoint_fix_cartanSliceSubalgebra
        ⟨R.cartanSlice 𝔱 x, R.cartanSlice_mem_compactCartanSubgroup 𝔱 h𝔱 x⟩, hb']
  have hweights (x : 𝔱) (i : Fin B.n) :
      R.chartAdjoint (b * R.cartanSlice 𝔱 x) (B.b i) = cartanSliceTwist B e a x i • B.b i := by
    let ψ := weightForm (B.weightSpace_ne_bot i)
    have hm : B.b i ∈ LieModule.weightSpace 𝔤ₘ ⇑ψ := B.mem i
    rw [R.chartAdjoint_mul_apply, R.chartAdjoint_cartanSlice_weight 𝔱 x hm, map_smul, ha,
      smul_smul]
    change (Complex.exp (ψ (e (1 ⊗ₜ[ℝ] x))) * a i) • B.b i = _
    rw [mul_comm, cartanSliceTwist]
  refine ⟨a, fun i => (R.chartAdjoint_apply b _).symm.trans (ha i), ?_,
    fun x h => (R.chartAdjoint_apply _ _).symm.trans (hH x h),
    fun x i => (R.chartAdjoint_apply _ _).symm.trans (hweights x i)⟩
  intro x hx i hi
  have hfixed : R.chartAdjoint (b * R.cartanSlice 𝔱 x) (B.b i) = B.b i := by
    rw [hweights, hi, one_smul]
  have hmem := R.mem_cartanSliceSubalgebra_of_fixed 𝔱 h𝔱 (hreg x hx) (hH x) hfixed
  apply (B.realWeight_eq_zero_iff i).mpr
  by_contra hw
  simpa using B.repr_eq_zero_of_mem (R.isSplitCartan_cartanSliceSubalgebra 𝔱 h𝔱).isLieAbelian hmem i hw

variable [T2Space G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]

set_option maxHeartbeats 600000 in
/-- The regular Cartan expansion in the real Cartan's exponential coordinates,
with its adjoint eigenvalues at the base point in the normalization. -/
theorem exists_sum_exp_of_cartanSliceDistribution (hR : R.IsInnerType)
    (h𝔱 : R.IsCartanSubalgebra 𝔱) (hX : IsRealRegular H X) (C : WeightBasis H)
    (b : G) (hb : ∀ y : 𝔱, R.adjoint b y = y)
    {V : Set 𝔱} (hV : IsOpen V) (hconn : IsPreconnected V)
    (hreg : ∀ x ∈ V, R.IsRegular (b * R.cartanSlice 𝔱 x))
    (μ : Measure G) [μ.IsHaarMeasure] (hright : μ.IsMulRightInvariant)
    (T : ManifoldTestFunction I G →ₗ[ℂ] ℂ) (hT : IsConjugationInvariantDistribution I T)
    (Θ : G → ℂ) (hΘ : ContinuousOn Θ {g | IsHarishChandraRegular I g})
    (hrep : ∀ φ : ManifoldTestFunction I G, Integrable (fun g => φ.val g * Θ g) μ ∧
      T φ = ∫ g, φ.val g * Θ g ∂μ)
    (ν : H →ₗ[ℂ] ℂ) (hν : Function.Injective fun w : rootReflectionGroup H => w.val ν)
    (hcentral : HasDistributionCentralCharacter T
      (highestWeightVermaCentralCharacter (R.isSplitCartan_cartanSliceSubalgebra 𝔱 h𝔱)
        hX (ν - C.rho X))) :
    ∃ (a : Fin B.n → ℂ) (c : rootReflectionGroup H → ℂ),
      (∀ i, complexGroupAdjoint I b (B.b i) = a i • B.b i) ∧
      Set.EqOn (fun x => cartanChamberDenominator B (C.rho X) e a x * Θ (b * R.cartanSlice 𝔱 x))
        (fun x => ∑ᶠ w, c w * Complex.exp (cartanSliceWeylRate e ν w x)) V := by
  obtain ⟨a, hbase, ha, hH, hweights⟩ := R.exists_cartanSliceTwist_of_regular 𝔱 B h𝔱 b
    (R.complexGroupAdjoint_fix_cartanSliceSubalgebra_of_adjoint_eq 𝔱 b hb) hreg
  obtain ⟨c, hc⟩ := exists_sum_exp_of_cartanRadialDistribution
    (E := R.lieAlgebra) (F := 𝔱) (G := G)
    (R.isSplitCartan_cartanSliceSubalgebra 𝔱 h𝔱) hX B C
    (R.cartanSlice 𝔱) (R.contMDiff_cartanSlice 𝔱) (R.cartanSlice_zero 𝔱)
    (R.cartanSlice_add 𝔱 h𝔱) e (R.baseChange_sliceTangent_cartanSlice 𝔱) b a hV hconn
    (fun x hx => R.isHarishChandraRegular_of_isRegular hR (hreg x hx)) ha
    (fun x _ => hH x) (fun x _ => hweights x) (R.isHarishChandraClass hR) μ hright
    T hT Θ hΘ hrep ν hν hcentral
  exact ⟨a, c, hbase, hc⟩

end Langlands.RealReductive.RealReductiveGroup
