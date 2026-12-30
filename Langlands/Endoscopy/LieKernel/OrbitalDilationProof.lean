import Langlands.Endoscopy.LieKernel.OrbitalOriginBound
import Langlands.Endoscopy.LieKernel.OrbitalVariation
import Langlands.Endoscopy.LieKernel.CartanProper
import Langlands.Endoscopy.LieKernel.WeylCartanFacts
import Langlands.Endoscopy.Weighted.JordanDeterminant
import Langlands.HarmonicAnalysis.LinearHaarScaling

/-! # Reduction of the one-Cartan bound to a single test at zero -/

noncomputable section
namespace Langlands.Endoscopy.LieKernel.OrbitalDilation

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology HarmonicAnalysis MeasureTheory MulAction
open QuotientIntegration Filter _root_.Topology
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

universe u

variable {F : Type u} [Field F]

/-- Multiplying an endomorphism by a nonzero scalar preserves its kernel, so
its determinant modulo the kernel is homogeneous of the quotient dimension. -/
theorem det_smul {V : Type*} [AddCommGroup V] [Module F V] (A : Module.End F V)
    {a : F} (ha : a ≠ 0) :
    detModuloKernel (a • A) =
      a ^ Module.finrank F (V ⧸ A.ker) * detModuloKernel A := by
  have hk : A.ker.map (LinearEquiv.refl F V : V →ₗ[F] V) = (a • A).ker := by
    rw [LinearMap.ker_smul _ _ ha]
    simp
  let e := Submodule.Quotient.equiv A.ker (a • A).ker (LinearEquiv.refl F V) hk
  unfold detModuloKernel
  rw [← LinearMap.det_smul]
  refine Eq.trans ?_ (LinearMap.det_conj _ e)
  congr 1
  ext x
  rfl

variable {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

/-- The discriminant has degree the dimension modulo the Cartan. -/
theorem discriminant_smul {a : F} (ha : a ≠ 0) (x : Space G) :
    lieDiscriminant F (a • x) =
      a ^ Module.finrank F (Space G ⧸ Cartan G x) * lieDiscriminant F x := by
  change detModuloKernel (LieAlgebra.ad F (Space G) (a • x)) =
    _ * detModuloKernel (LieAlgebra.ad F (Space G) x)
  rw [map_smul]
  exact det_smul _ ha

set_option maxHeartbeats 600000 in
/-- The scheme centralizer is unchanged under multiplication by a nonzero scalar.
On each affine refinement the adjoint equation is linear and the scalar maps to a unit. -/
theorem centralizer_smul {a : F} (ha : a ≠ 0) (x : Space G) :
    Lie.elementCentralizer G (a • x).toMul = Lie.elementCentralizer G x.toMul := by
  ext V y
  have key : ∀ (A : Type u) [CommRing A] [Algebra (CommRingCat.of F) A]
      (g : Lie.AffinePoints G A),
      Commute (Lie.constant G g)
          (lieKernelMap G (Algebra.ofId (CommRingCat.of F) A) (a • x).toMul).val ↔
        Commute (Lie.constant G g)
          (lieKernelMap G (Algebra.ofId (CommRingCat.of F) A) x.toMul).val := by
    intro A _ _ g
    let i := Algebra.ofId (CommRingCat.of F) A
    rw [Lie.commute_constant_iff, Lie.commute_constant_iff]
    change adjoint G A g (lieKernelMapLinear G i (a • x)) = lieKernelMapLinear G i (a • x) ↔
      adjoint G A g (lieKernelMapLinear G i x) = lieKernelMapLinear G i x
    rw [LinearMap.map_smulₛₗ, map_smul]
    exact ((isUnit_iff_ne_zero.mpr ha).map i.toRingHom).smul_left_cancel
  exact ⟨fun h A _ _ b => (key A (b ≫ y)).1 (h A b),
    fun h A _ _ b => (key A (b ≫ y)).2 (h A b)⟩

/-- Nonzero scalar multiples of regular semisimple vectors remain regular semisimple. -/
theorem regular_smul {a : F} (ha : a ≠ 0) {x : Space G} (hx : Regular G x) :
    Regular G (a • x) := by
  obtain ⟨hd, S, t, ht, he⟩ := hx
  refine ⟨?_, S, t, ht, by rwa [centralizer_smul ha]⟩
  rw [discriminant_smul ha]
  exact mul_ne_zero (pow_ne_zero _ ha) hd

variable [LocallyOfFiniteType G.X.hom]

/-- The rational stabilizer is unchanged under nonzero dilation. -/
theorem torus_smul {a : F} (ha : a ≠ 0) (x : Space G) :
    torus G (a • x) = torus G x := by
  ext g
  rw [mem_stabilizer_iff, mem_stabilizer_iff,
    show g • (a • x) = a • (g • x) from (conjugation G g).map_smul a x]
  exact (isUnit_iff_ne_zero.mpr ha).smul_left_cancel

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

omit [LocallyOfFiniteType G.X.hom] [ValuativeRel F] [IsNonarchimedeanLocalField F] in
/-- A compact set contracts uniformly into a given neighbourhood of zero. -/
theorem eventually_contract {K U : Set (Space G)} (hK : IsCompact K)
    (hU : U ∈ 𝓝 (0 : Space G)) : ∀ᶠ a in 𝓝 (0 : F), ∀ z ∈ K, a • z ∈ U := by
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  have : ContinuousSMul F (Space G) := IsModuleTopology.toContinuousSMul F _
  refine hK.eventually_forall_of_forall_eventually fun z _ => ?_
  have h : Tendsto (fun p : F × Space G => p.1 • p.2) (𝓝 ((0 : F), z)) (𝓝 0) :=
    (continuous_fst.smul continuous_snd : Continuous fun p : F × Space G => p.1 • p.2).tendsto'
      _ _ (zero_smul F z)
  exact h hU

variable [CharZero F] {ψ : UnitaryAdditiveCharacter F}

open ActionOrbital in
/-- Pointwise domination by the real part of a test bounds the corresponding
orbital integral, using absolute convergence for the dominating test. -/
theorem norm_orbital_le (hG : IsConnectedReductive G) (P : Kernel G ψ)
    {x : Space G} (hx : Regular G x) (f : Space G → ℂ) (φ : SchwartzBruhat (Space G))
    {M : ℝ} (hM : 0 ≤ M) (h : ∀ z, ‖f z‖ ≤ M * (φ.val z).re) :
    ‖orbitalIntegral (rationalPoints G) x (P.measures x hx).ν f‖ ≤
      M * ‖orbitalIntegral (rationalPoints G) x (P.measures x hx).ν φ.val‖ := by
  let ν := (P.measures x hx).ν
  let u := orbitFunction (rationalPoints G) x φ.val
  have hi : Integrable u ν := Kernel.converges hG P x hx φ
  unfold orbitalIntegral
  calc
    _ ≤ ∫ q, M * (u q).re ∂ν := by
      refine norm_integral_le_of_norm_le (hi.re.const_mul M) (ae_of_all _ fun q => ?_)
      induction q using Quotient.inductionOn with
      | h g => exact h (g⁻¹ • x)
    _ = M * (∫ q, u q ∂ν).re := by
      rw [integral_const_mul]
      exact congrArg (M * ·) (integral_re hi)
    _ ≤ _ := mul_le_mul_of_nonneg_left (Complex.re_le_norm _) hM

set_option maxHeartbeats 600000 in
/-- A dominating test after dilation controls the original integral with one
explicit power of the absolute value of the scalar. -/
theorem norm_J_dilate_le (hG : IsConnectedReductive G) (P : Kernel G ψ)
    (hcoh : CoherentMeasures G P.dg P.measures) {x : Space G} (hx : Regular G x)
    (f φ : SchwartzBruhat (Space G)) {a : F} (ha : a ≠ 0) {M : ℝ} (hM : 0 ≤ M)
    (h : ∀ z, ‖f.val z‖ ≤ M * (φ.val (a • z)).re) :
    ‖P.J x f‖ * Real.sqrt (LocalField.residueNormalizedAbsoluteValue F a ^
        Module.finrank F (Space G ⧸ Cartan G x)) ≤ M * ‖P.J (a • x) φ‖ := by
  let f' := fun z : Space G => f.val (a⁻¹ • z)
  have hf' : ∀ z, ‖f' z‖ ≤ M * (φ.val z).re := by
    intro z
    simpa only [f', smul_inv_smul₀ ha] using h (a⁻¹ • z)
  have hf : ∀ g : rationalPoints G, f.val (g⁻¹ • x) = f' (g⁻¹ • (a • x)) := by
    intro g
    unfold f'
    rw [show g⁻¹ • (a • x) = a • (g⁻¹ • x) from (conjugation G g⁻¹).map_smul a x,
      inv_smul_smul₀ ha]
  have hy := regular_smul ha hx
  have ht := torus_smul ha x
  have hD : lieDiscriminantFactor F (a • x) =
      Real.sqrt (LocalField.residueNormalizedAbsoluteValue F a ^
        Module.finrank F (Space G ⧸ Cartan G x)) * lieDiscriminantFactor F x := by
    rw [lieDiscriminantFactor, lieDiscriminantFactor, discriminant_smul ha, map_mul,
      map_pow, Real.sqrt_mul (pow_nonneg (AbsoluteValue.nonneg _ _) _)]
  have hb := norm_orbital_le hG P hy f' φ hM hf'
  unfold Kernel.J
  rw [dite_eq_left_of_eq_true (eq_true hx), dite_eq_left_of_eq_true (eq_true hy),
    P.measures_congr_ν hcoh hy hx ht, orbitalIntegral_map_orbitQuotientCongr ht _ f' f.val hf,
    norm_mul, norm_mul, hD, Complex.ofReal_mul, norm_mul, Complex.norm_real (Real.sqrt _),
    Real.norm_eq_abs, abs_of_nonneg (Real.sqrt_nonneg _)]
  let r := Real.sqrt (LocalField.residueNormalizedAbsoluteValue F a ^
    Module.finrank F (Space G ⧸ Cartan G x))
  have hp : 0 ≤ r * ‖(lieDiscriminantFactor F x : ℂ)‖ :=
    mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)
  convert mul_le_mul_of_nonneg_left hb hp using 1 <;> dsimp [r] <;> ring

/-- For each fixed centralizer, shrink both the support of the test and the
compact support of its Cartan restriction into the prescribed neighbourhoods. -/
theorem bound_of_origin (hG : IsConnectedReductive G) (P : Kernel G ψ)
    (hcoh : CoherentMeasures G P.dg P.measures) (f : SchwartzBruhat (Space G))
    {x : Space G} (hx : Regular G x) {V : Set (Space G)} (hV : IsClopen V)
    (hVc : IsCompact V) (h0 : 0 ∈ V) {U : Set (Space G)} (hU : U ∈ 𝓝 (0 : Space G))
    {c : ℝ} (hc : ∀ y ∈ U, Regular G y → torus G y = torus G x →
      ‖P.J y (Hecke.TestFunction.characteristic hV hVc)‖ ≤ c) :
    ∃ C : ℝ, 0 < C ∧ ∀ y, Regular G y → torus G y = torus G x → ‖P.J y f‖ ≤ C := by
  let φ : SchwartzBruhat (Space G) := Hecke.TestFunction.characteristic hV hVc
  let J := fun v : Cartan G x => P.J v.val f
  have hJ : HasCompactSupport J :=
    Kernel.J_cartan_hasCompactSupport CartanProper.cartanProperness hG P f hx
  have hv := eventually_contract f.hasCompactSupport.isCompact (hV.isOpen.mem_nhds h0)
  have hu := eventually_contract (hJ.isCompact.image continuous_subtype_val) hU
  have := LinearHaarScaling.Internal.nhdsNE_neBot (F := F)
  have hne : ∀ᶠ a in 𝓝[≠] (0 : F), a ≠ 0 := self_mem_nhdsWithin
  obtain ⟨a, ha, haV, haU⟩ := (hne.and ((hv.and hu).filter_mono nhdsWithin_le_nhds)).exists
  obtain ⟨M, hM⟩ := f.hasCompactSupport.exists_bound_of_continuous f.continuous
  have hM0 := (norm_nonneg _).trans (hM 0)
  have hdom : ∀ z, ‖f.val z‖ ≤ M * (φ.val (a • z)).re := by
    intro z
    change ‖f.val z‖ ≤ M * (V.indicator (fun _ => (1 : ℂ)) (a • z)).re
    by_cases hz : a • z ∈ V
    · rw [Set.indicator_of_mem hz, Complex.one_re, mul_one]
      exact hM z
    · have hf : f.val z = 0 := by
        by_contra h
        exact hz (haV z (subset_tsupport _ h))
      rw [Set.indicator_of_notMem hz, hf, norm_zero, Complex.zero_re, mul_zero]
  let r := Real.sqrt (LocalField.residueNormalizedAbsoluteValue F a ^
    Module.finrank F (Space G ⧸ Cartan G x))
  have hr : 0 < r := Real.sqrt_pos.mpr (pow_pos (AbsoluteValue.pos _ ha) _)
  refine ⟨max 1 (M * c / r), lt_of_lt_of_le one_pos (le_max_left _ _), fun y hy ht => ?_⟩
  by_cases hzero : P.J y f = 0
  · rw [hzero, norm_zero]
    exact zero_le_one.trans (le_max_left _ _)
  have hC := (WeylCartanFacts.cartan_eq_iff_torus_eq hx hy).mpr ht
  have hyC : y ∈ Cartan G x := by
    rw [← hC]
    exact self_mem_cartan y
  have hay : a • y ∈ U := haU y ⟨⟨y, hyC⟩, subset_tsupport J hzero, rfl⟩
  have hb := hc _ hay (regular_smul ha hy) ((torus_smul ha y).trans ht)
  have hd := norm_J_dilate_le hG P hcoh hy f φ ha hM0 hdom
  rw [hC] at hd
  exact le_trans ((le_div_iff₀ hr).mpr (hd.trans (mul_le_mul_of_nonneg_left hb hM0)))
    (le_max_right _ _)

/-- The local estimate at zero for one neighbourhood test implies the global
one-Cartan bound for all Schwartz–Bruhat tests. -/
theorem orbitalDilation : OrbitalDilationStatement.{u} := by
  intro h F _ _ _ _ _ G _ _ hG ψ P hcoh f x hx
  obtain ⟨V, hV, hVc, h0, U, hU, c, hc⟩ := h G hG ψ P hcoh x hx
  exact bound_of_origin hG P hcoh f hx hV hVc h0 hU hc

end Langlands.Endoscopy.LieKernel.OrbitalDilation
