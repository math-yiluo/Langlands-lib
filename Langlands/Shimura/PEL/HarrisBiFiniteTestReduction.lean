import Langlands.Analysis.CompactLinearParameterIntegralProof
import Langlands.Analysis.Local.CompactFactorizationHaar
import Langlands.Analysis.OperatorTraceProof
import Langlands.Representation.Archimedean.OrthogonalGroupAveraging
import Langlands.Representation.FiniteVectors
import Langlands.Representation.FunctionAction
import Langlands.Shimura.PEL.HarrisGKDeterminationGeometry
import Langlands.Shimura.PEL.HarrisKottwitzCentralizerHaar
import Langlands.Shimura.PEL.HarrisKottwitzFiniteTrace
import Langlands.Shimura.PEL.HarrisKottwitzHaarScaling
import Langlands.Shimura.PEL.HarrisKottwitzIntegratedAction
import Langlands.Shimura.PEL.HarrisPseudoCoefficientInputs
import Langlands.Shimura.Unitary.HarrisClozelRealPlaceInputs
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Group.Measure
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Topology.ContinuousMap.Algebra
import Mathlib.Topology.ContinuousMap.Star
import Mathlib.Topology.PartitionOfUnity

/-! # Bi-finite reduction for Harris test functions -/

noncomputable section

open Algebra NumberField Set MeasureTheory MeasureTheory.Measure
open Langlands.Analysis.OperatorIdeals
open Langlands.FiniteVectors Langlands.FunctionAction
open scoped ComplexConjugate ContDiff TensorProduct

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

private theorem exists_reproducingWeight {K : Type*} [Group K] [TopologicalSpace K]
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (ν : Measure K) [IsHaarMeasure ν] (W : Submodule ℂ C(K, ℂ))
    [FiniteDimensional ℂ W] :
    ∃ w : W, ∀ v : W, (∫ k, conj (w.val k) * v.val k ∂ν) = v.val 1 := by
  have integrablePair (w v : W) : Integrable (fun k => conj (w.val k) * v.val k) ν :=
    ((Complex.continuous_conj.comp w.val.continuous).mul v.val.continuous).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let pair : W →ₗ[ℝ] Module.Dual ℂ W :=
    { toFun := fun w =>
        { toFun := fun v => ∫ k, conj (w.val k) * v.val k ∂ν
          map_add' := fun v v' => by
            change (∫ k, conj (w.val k) * (v.val k + v'.val k) ∂ν) = _
            simp_rw [mul_add]
            exact integral_add (integrablePair w v) (integrablePair w v')
          map_smul' := fun c v => by
            change (∫ k, conj (w.val k) * (c * v.val k) ∂ν) =
              c * (∫ k, conj (w.val k) * v.val k ∂ν)
            simp_rw [mul_left_comm (conj _) c]
            exact integral_const_mul _ _ }
      map_add' := fun w w' => by
        ext v
        change (∫ k, conj (w.val k + w'.val k) * v.val k ∂ν) = _
        simp_rw [map_add, add_mul]
        exact integral_add (integrablePair w v) (integrablePair w' v)
      map_smul' := fun c w => by
        ext v
        change (∫ k, conj (c • w.val k) * v.val k ∂ν) =
          c • (∫ k, conj (w.val k) * v.val k ∂ν)
        simp_rw [Complex.real_smul, map_mul, Complex.conj_ofReal, mul_assoc]
        exact integral_const_mul _ _ }
  have injectivePair : Function.Injective pair := by
    refine (injective_iff_map_eq_zero pair).mpr fun w hw => ?_
    by_contra hn
    have hne : ∃ k, w.val k ≠ 0 := by
      by_contra hall
      push Not at hall
      exact hn (Subtype.ext (ContinuousMap.ext hall))
    obtain ⟨k, hk⟩ := hne
    have hpos : 0 < ∫ l, ‖w.val l‖ ^ 2 ∂ν :=
      (w.val.continuous.norm.pow 2).integral_pos_of_hasCompactSupport_nonneg_nonzero
        (HasCompactSupport.of_compactSpace _) (fun _ => sq_nonneg _) (pow_ne_zero _ (norm_ne_zero_iff.mpr hk))
    have heq : (∫ l, conj (w.val l) * w.val l ∂ν) = 0 :=
      congrArg (fun φ : Module.Dual ℂ W => φ w) hw
    simp_rw [Complex.conj_mul', ← Complex.ofReal_pow, integral_complex_ofReal] at heq
    exact (ne_of_gt hpos) (Complex.ofReal_eq_zero.mp heq)
  let : FiniteDimensional ℝ W := Module.Finite.trans ℂ W
  let : FiniteDimensional ℝ (Module.Dual ℂ W) := Module.Finite.trans ℂ _
  have hdim : Module.finrank ℝ W = Module.finrank ℝ (Module.Dual ℂ W) := by
    rw [← Module.finrank_mul_finrank ℝ ℂ W,
      ← Module.finrank_mul_finrank ℝ ℂ (Module.Dual ℂ W), Subspace.dual_finrank_eq]
  let ev : Module.Dual ℂ W :=
    { toFun := fun v => v.val 1
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  exact (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).mp injectivePair ev |>.imp
    (fun w hw v => congrArg (fun φ : Module.Dual ℂ W => φ v) hw)

private def convolveRight {G : Type*} [Group G] {K : Subgroup G} [MeasurableSpace K]
    (ν : Measure K) (ψ : K → ℂ) (f : G → ℂ) (g : G) : ℂ :=
  ∫ k, ψ k * f (g * (k.val)⁻¹) ∂ν

private theorem exists_weight_and_finite_rightConvolution
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    {K L : Subgroup G} (hKL : K ≤ L)
    [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (ν : Measure K) [IsHaarMeasure ν] [IsMulRightInvariant ν]
    (f : G → ℂ) (hf : Continuous f) (hfinite : IsFiniteVector (functionRepresentation L G) f) :
    ∃ ψ : C(K, ℂ), (∀ g : G, (∫ k, ψ k * f ((k.val)⁻¹ * g) ∂ν) = f g) ∧
      ∃ U : Submodule ℂ (G → ℂ), FiniteDimensional ℂ U ∧
        ∀ (a : L) (b : K), (fun g => convolveRight ν ψ f (a.val * g * b.val)) ∈ U := by
  let Λ := functionRepresentation L G
  let S := orbitSubrepresentation Λ f
  let : FiniteDimensional ℂ S.toSubmodule := hfinite
  have continuousMember (s : S.toSubmodule) : Continuous (s.val : G → ℂ) := by
    rcases s with ⟨s, hs⟩
    change Continuous s
    change s ∈ orbitSpan Λ f at hs
    induction hs using Submodule.span_induction with
    | mem _ hv =>
      obtain ⟨a, rfl⟩ := hv
      exact hf.comp (continuous_const.mul continuous_id)
    | zero => exact continuous_const
    | add _ _ _ _ h₁ h₂ => exact h₁.add h₂
    | smul c _ _ h => exact continuous_const.smul h
  let r := S.toRepresentation.comp (Subgroup.inclusion hKL)
  have continuousOrbit (s : S.toSubmodule) : Continuous fun k => r k s := by
    apply Continuous.subtype_mk
    exact continuous_pi fun g =>
      (continuousMember s).comp ((continuous_subtype_val.inv).mul continuous_const)
  let b := Module.finBasis ℂ S.toSubmodule
  let toEnd := b.constr ℂ (M' := S.toSubmodule)
  have toEnd_orbit (k : K) : toEnd (fun i => r k (b i)) = r k :=
    b.ext fun i => b.constr_basis ℂ _ i
  let coeff : Module.Dual ℂ (Module.End ℂ S.toSubmodule) →ₗ[ℂ] C(K, ℂ) :=
    { toFun := fun ℓ => ⟨fun k => ℓ (r k), by
        have h := (ℓ.comp toEnd.toLinearMap).continuous_of_finiteDimensional.comp
          (continuous_pi fun i => continuousOrbit (b i))
        exact h.congr fun k => congrArg ℓ (toEnd_orbit k)⟩
      map_add' := fun _ _ => ContinuousMap.ext fun _ => rfl
      map_smul' := fun _ _ => ContinuousMap.ext fun _ => rfl }
  let W := LinearMap.range coeff
  obtain ⟨w, hw⟩ := exists_reproducingWeight ν W
  let starMap : C(K, ℂ) →ₗ⋆[ℂ] C(K, ℂ) := (starLinearEquiv ℂ).toLinearMap
  let ψ := starMap w.val
  have hψ (k : K) : ψ k = conj (w.val k) := rfl
  refine ⟨ψ, ?_, ?_⟩
  · intro g
    let s : S.toSubmodule := ⟨f, self_mem_orbitSpan Λ f⟩
    let ℓ : Module.Dual ℂ (Module.End ℂ S.toSubmodule) :=
      ((LinearMap.proj g).comp S.toSubmodule.subtype).comp (LinearMap.applyₗ s)
    let v : W := ⟨coeff ℓ, LinearMap.mem_range_self coeff ℓ⟩
    have hv (k : K) : v.val k = f ((k.val)⁻¹ * g) := rfl
    simpa only [hv, hψ, OneMemClass.coe_one, inv_one, one_mul] using hw v
  let T := W.map starMap
  let : FiniteDimensional ℂ T := (Submodule.fg_iff_finiteDimensional T).mp
    ((Module.Finite.iff_fg.mp (inferInstance : Module.Finite ℂ W)).map starMap)
  have rightTranslate (k₀ : K) : ∃ t : T, ∀ k, t.val k = ψ (k * k₀) := by
    obtain ⟨ℓ, hℓ⟩ := w.prop
    let ℓ' := ℓ.comp (LinearMap.mulRight ℂ (r k₀))
    let t : T := ⟨starMap (coeff ℓ'), Submodule.mem_map.mpr
      ⟨coeff ℓ', LinearMap.mem_range_self coeff ℓ', rfl⟩⟩
    refine ⟨t, fun k => ?_⟩
    change conj (ℓ (r k * r k₀)) = conj (w.val (k * k₀))
    rw [← map_mul, ← hℓ]
    rfl
  have integrableProduct (s : S.toSubmodule) (t : T) (g : G) :
      Integrable (fun k : K => t.val k * s.val (g * (k.val)⁻¹)) ν :=
    (t.val.continuous.mul ((continuousMember s).comp
      (continuous_const.mul continuous_subtype_val.inv))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  let conv : S.toSubmodule →ₗ[ℂ] T →ₗ[ℂ] (G → ℂ) :=
    LinearMap.mk₂ ℂ (fun s t => convolveRight ν t.val s.val)
      (fun s s' t => by
        funext g
        change (∫ k : K, t.val k * (s.val (g * (k.val)⁻¹) + s'.val (g * (k.val)⁻¹)) ∂ν) = _
        simp_rw [mul_add]
        exact integral_add (integrableProduct s t g) (integrableProduct s' t g))
      (fun c s t => by
        funext g
        change (∫ k : K, t.val k * (c * s.val (g * (k.val)⁻¹)) ∂ν) =
          c * (∫ k : K, t.val k * s.val (g * (k.val)⁻¹) ∂ν)
        simp_rw [mul_left_comm (t.val _) c]
        exact integral_const_mul _ _)
      (fun s t t' => by
        funext g
        change (∫ k : K, (t.val k + t'.val k) * s.val (g * (k.val)⁻¹) ∂ν) = _
        simp_rw [add_mul]
        exact integral_add (integrableProduct s t g) (integrableProduct s t' g))
      (fun c s t => by
        funext g
        change (∫ k : K, (c * t.val k) * s.val (g * (k.val)⁻¹) ∂ν) =
          c * (∫ k : K, t.val k * s.val (g * (k.val)⁻¹) ∂ν)
        simp_rw [mul_assoc]
        exact integral_const_mul _ _)
  let U := (TensorProduct.lift conv).range
  refine ⟨U, inferInstance, fun a b₀ => ?_⟩
  let s : S.toSubmodule := ⟨Λ a⁻¹ f, action_mem_orbitSpan Λ a⁻¹ f⟩
  have hs (x : G) : s.val x = f (a.val * x) := by
    change f (((a⁻¹ : L).val)⁻¹ * x) = _
    rw [Subgroup.coe_inv, inv_inv]
  obtain ⟨t, ht⟩ := rightTranslate b₀
  refine ⟨TensorProduct.tmul ℂ s t, ?_⟩
  rw [TensorProduct.lift.tmul]
  funext g
  change (∫ k : K, t.val k * s.val (g * (k.val)⁻¹) ∂ν) =
    ∫ k : K, ψ k * f (a.val * g * b₀.val * (k.val)⁻¹) ∂ν
  simp_rw [ht, hs, ← mul_assoc]
  rw [← integral_mul_right_eq_self (fun k : K => ψ k * f (a.val * g * b₀.val * k.val⁻¹)) b₀]
  simp only [Subgroup.coe_mul, mul_inv_rev, mul_assoc, mul_inv_cancel_left]

private theorem exists_localModel_compactIntegral {K X : Type*} {d : ℕ}
    [TopologicalSpace K] [T2Space K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (ν : Measure K) [IsFiniteMeasure ν] (ψ : C(K, ℂ)) (f : X → ℂ)
    (coord : X → (Fin d → ℝ)) (shift : K → X → X) (x₀ : X)
    (R : K → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ)) (hR : Continuous R)
    (hRcoord : ∀ k x, R k (coord x) = coord (shift k x))
    (hcont : ∀ x, Continuous fun k => f (shift k x))
    (hlocal : ∀ k, ∃ Ω F, IsOpen Ω ∧ coord (shift k x₀) ∈ Ω ∧ ContDiffOn ℝ ∞ F Ω ∧
      ∀ x, coord x ∈ Ω → f x = F (coord x)) :
    ∃ V F, IsOpen V ∧ coord x₀ ∈ V ∧ ContDiffOn ℝ ∞ F V ∧
      ∀ x, coord x ∈ V → (∫ k, ψ k * f (shift k x) ∂ν) = F (coord x) := by
  choose Ω F hΩ hmem hF hfF using hlocal
  have hjoint : Continuous fun p : K × (Fin d → ℝ) => R p.1 p.2 :=
    (hR.comp continuous_fst).clm_apply continuous_snd
  have htube (k : K) : ∃ U : Set K, ∃ V : Set (Fin d → ℝ), IsOpen U ∧ IsOpen V ∧ k ∈ U ∧
      coord x₀ ∈ V ∧ U ×ˢ V ⊆ (fun p : K × (Fin d → ℝ) => R p.1 p.2) ⁻¹' Ω k := by
    refine isOpen_prod_iff.mp ((hΩ k).preimage hjoint) k (coord x₀) ?_
    change R k (coord x₀) ∈ Ω k
    rw [hRcoord]
    exact hmem k
  choose U V hU hV hkU hgV hUV using htube
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover U hU
    (fun k _ => mem_iUnion.mpr ⟨k, hkU k⟩)
  have hcover : (univ : Set K) ⊆ ⋃ i : t, U i := by
    intro k hk
    obtain ⟨i, hi, hki⟩ : ∃ i ∈ t, k ∈ U i := by simpa using ht hk
    exact mem_iUnion.mpr ⟨⟨i, hi⟩, hki⟩
  obtain ⟨θ, hθ⟩ := PartitionOfUnity.exists_isSubordinate isClosed_univ
    (fun i : t => U i) (fun i => hU i) hcover
  let V₀ : Set (Fin d → ℝ) := ⋂ i ∈ t, V i
  have hV₀ : IsOpen V₀ := isOpen_biInter_finset fun i _ => hV i
  have hgV₀ : coord x₀ ∈ V₀ := mem_iInter₂.mpr fun i _ => hgV i
  have hgood (i : t) (k : K) (hk : k ∈ tsupport (θ i)) (y : Fin d → ℝ) (hy : y ∈ V₀) :
      R k y ∈ Ω i := by
    have hp : (k, y) ∈ U i ×ˢ V i := ⟨hθ i hk, biInter_subset_of_mem i.2 hy⟩
    exact hUV i hp
  let weight (i : t) : K → ℂ := fun k => ((θ i k : ℝ) : ℂ) * ψ k
  have hweight (i : t) : Continuous (weight i) :=
    (Complex.continuous_ofReal.comp (θ i).continuous).mul ψ.continuous
  refine ⟨V₀, fun y => ∑ i : t, ∫ k in tsupport (θ i), weight i k * F i (R k y) ∂ν,
    hV₀, hgV₀, ?_, ?_⟩
  · refine ContDiffOn.sum fun i _ => ?_
    exact (Langlands.Analysis.compactLinearParameterIntegral K (Fin d → ℝ) (Fin d → ℝ) ν
      (tsupport (θ i)) (isClosed_tsupport _).isCompact V₀ hV₀ (Ω i) (hΩ i) (weight i)
      (hweight i) R hR (F i) (hF i) (hgood i)).1
  · intro x hx
    have hsum (k : K) : ∑ i : t, ((θ i k : ℝ) : ℂ) = 1 := by
      have h := θ.sum_eq_one (mem_univ k)
      rw [finsum_eq_sum_of_fintype] at h
      rw [← Complex.ofReal_sum, h, Complex.ofReal_one]
    have hint (i : t) : Integrable (fun k : K => weight i k * f (shift k x)) ν :=
      ((hweight i).mul (hcont x)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    calc
      _ = ∫ k : K, ∑ i : t, weight i k * f (shift k x) ∂ν := by
        congr 1
        funext k
        simp_rw [weight, mul_assoc]
        rw [← Finset.sum_mul, hsum, one_mul]
      _ = ∑ i : t, ∫ k : K, weight i k * f (shift k x) ∂ν :=
        integral_finsetSum _ fun i _ => hint i
      _ = _ := by
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [← setIntegral_eq_integral_of_forall_compl_eq_zero (s := tsupport (θ i))
          (fun k hk => by
            change ((θ i k : ℝ) : ℂ) * ψ k * f (shift k x) = 0
            rw [image_eq_zero_of_notMem_tsupport hk, Complex.ofReal_zero, zero_mul, zero_mul])]
        refine setIntegral_congr_fun (isClosed_tsupport _).measurableSet fun k hk => ?_
        have hkg : coord (shift k x) ∈ Ω i := by
          rw [← hRcoord]
          exact hgood i k hk _ hx
        rw [hfF i _ hkg, hRcoord]

private theorem isSmoothReal_convolveRight {A : Type*} [Ring A] [Algebra ℚ A]
    [Module.Finite ℚ A] (σ : AlgebraInvolution ℚ A) {K : Subgroup (σ.Points ℝ)}
    [T2Space K] [CompactSpace K] [MeasurableSpace K] [BorelSpace K]
    (ν : Measure K) [IsFiniteMeasure ν] (ψ : C(K, ℂ))
    {f : σ.Points ℝ → ℂ} (hf : σ.IsSmoothReal f) :
    σ.IsSmoothReal (convolveRight ν ψ f) := by
  intro d c g₀
  let B := ℝ ⊗[ℚ] A
  let : TopologicalSpace B := moduleTopology ℝ B
  have : IsTopologicalRing B := IsModuleTopology.isTopologicalRing ℝ B
  have hcoord : Continuous fun g : σ.Points ℝ => g.realElement :=
    Units.continuous_val.comp (continuous_fst.comp continuous_subtype_val)
  have hinv : Continuous fun k : K => (k.val⁻¹).realElement :=
    hcoord.comp continuous_subtype_val.inv
  let R : K → (Fin d → ℝ) →L[ℝ] (Fin d → ℝ) := fun k =>
    AlgebraInvolution.coordinateRightMul c (k.val⁻¹).realElement
  have hRapply (k : K) (y : Fin d → ℝ) :
      R k y = c (c.symm y * (k.val⁻¹).realElement) := rfl
  have hR : Continuous R := by
    refine continuous_clm_apply.mpr fun y => ?_
    simp only [hRapply]
    exact (IsModuleTopology.continuous_of_linearMap c.toLinearMap).comp (continuous_const.mul hinv)
  have hRcoord (k : K) (g : σ.Points ℝ) :
      R k (c g.realElement) = c (g * k.val⁻¹).realElement := by
    rw [AlgebraInvolution.Points.realElement_mul]
    exact AlgebraInvolution.coordinateRightMul_apply c _ _
  exact exists_localModel_compactIntegral ν ψ f (fun g => c g.realElement)
    (fun k g => g * k.val⁻¹) g₀ R hR hRcoord
    (fun _ => (continuous_of_isSmoothReal σ hf).comp (continuous_const.mul continuous_subtype_val.inv))
    (fun k => hf d c (g₀ * k.val⁻¹))

private theorem convolveRight_covariant {G : Type*} [Group G] {K : Subgroup G}
    [MeasurableSpace K] (ν : Measure K) (ψ : K → ℂ) {f : G → ℂ} {a : G} {c : ℂ}
    (h : ∀ g, f (a * g) = c * f g) (g : G) :
    convolveRight ν ψ f (a * g) = c * convolveRight ν ψ f g := by
  unfold convolveRight
  simp_rw [mul_assoc a, h, mul_left_comm (ψ _) c]
  exact integral_const_mul _ _

universe u v w h

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "G₁" => ↥(normOne σ)
local notation "K∞" => D.archimedeanCentralizer C
local notation "K₀" => harrisCompactFactor D C

private def compactToNormOne : K₀ →* G₁ :=
  Subgroup.inclusion fun g hk => by
    change (multiplier σ g) ^ 2 = 1
    rw [show multiplier σ g = 1 from hk.2, one_pow]

private theorem hasCompactSupport_convolveRight [CompactSpace K₀] [MeasurableSpace K₀]
    (ν : Measure K₀) (ψ : C(K₀, ℂ)) {f : G → ℂ}
    (hf : HasCompactSupport (fun g : G₁ => f g.val)) :
    HasCompactSupport fun g : G₁ => convolveRight ν ψ f g.val := by
  let : Module.Finite ℚ A := D.finite_rat
  have : T2Space G₁ := t2Space_normOne σ
  let ι := compactToNormOne D C
  have hι : Continuous ι := continuous_subtype_val.subtype_mk _
  let M := (fun q : G₁ × K₀ => q.1 * ι q.2) '' (tsupport (fun g : G₁ => f g.val) ×ˢ univ)
  have hM : IsCompact M := (hf.prod isCompact_univ).image (continuous_fst.mul (hι.comp continuous_snd))
  refine HasCompactSupport.intro hM fun g hg => ?_
  have hzero (k : K₀) : f (g.val * k.val⁻¹) = 0 := by
    by_contra hk
    apply hg
    exact ⟨(g * (ι k)⁻¹, k), ⟨subset_tsupport _ hk, mem_univ _⟩, by simp⟩
  simp [convolveRight, hzero]

private theorem exists_biFinite_convolution
    {χ : Subgroup.center G →* ℂˣ} [MeasurableSpace K₀] [BorelSpace K₀] [CompactSpace K₀]
    (ν : Measure K₀) [IsHaarMeasure ν] [IsMulRightInvariant ν]
    (f : TestFunction σ χ) (hf : IsLeftCompactFinite D C f.toFun) :
    ∃ (ψ : C(K₀, ℂ)) (f' : TestFunction σ χ),
      (∀ g : G, (∫ k, ψ k * f.toFun (k.val⁻¹ * g) ∂ν) = f.toFun g) ∧
      f'.toFun = convolveRight ν ψ f.toFun ∧
      Langlands.Shimura.ClozelRealPlace.IsBiFinite K∞ f'.toFun ∧
      (IsCentrallyCovariant D f → IsCentrallyCovariant D f') := by
  let : Module.Finite ℚ A := D.finite_rat
  have : T2Space G := AlgebraInvolution.points_t2Space σ ℝ
  obtain ⟨ψ, hleft, U, hU, hmem⟩ := exists_weight_and_finite_rightConvolution
    (K := K₀) (L := K∞) inf_le_left ν f.toFun (continuous_of_isSmoothReal σ f.smooth) hf
  let f' : TestFunction σ χ :=
    { toFun := convolveRight ν ψ f.toFun
      smooth := isSmoothReal_convolveRight σ ν ψ f.smooth
      compact := hasCompactSupport_convolveRight D C ν ψ f.compact
      equivariant := fun r => convolveRight_covariant ν ψ (f.equivariant r) }
  refine ⟨ψ, f', hleft, rfl, ?_, fun h z => convolveRight_covariant ν ψ (h z)⟩
  apply Submodule.finiteDimensional_of_le (S₂ := U)
  apply Submodule.span_le.mpr
  rintro _ ⟨⟨a, b⟩, rfl⟩
  let b₀ : K₀ := ⟨(normalized σ b.val).val, normalized_mem_harrisCompactFactor D C b⟩
  let r : positiveRealScalars := ⟨scale σ b.val, scale_mem_positiveRealScalars σ b.val⟩
  have hb : (scalarCentral σ r.val).val * b₀.val = b.val :=
    scalarPoint_mul_normalized σ b.val
  have hcentral (x : G) : x * (scalarCentral σ r.val).val = (scalarCentral σ r.val).val * x :=
    Subgroup.mem_center_iff.mp (scalarCentral σ r.val).prop x
  have htranslate (g : G) : f'.toFun (a.val * g * b.val) =
      (χ (scalarCentral σ r.val) : ℂ) * f'.toFun (a.val * g * b₀.val) := by
    rw [← hb, ← mul_assoc, hcentral, mul_assoc]
    exact f'.equivariant r _
  change (fun g : G => f'.toFun (a.val * g * b.val)) ∈ U
  rw [funext htranslate]
  exact U.smul_mem (χ (scalarCentral σ r.val) : ℂ) (hmem a b₀)

private theorem integral_compact_translate
    {K X V : Type*} [TopologicalSpace K] [TopologicalSpace X] [T2Space K] [T2Space X]
    [CompactSpace K] [MeasurableSpace K] [MeasurableSpace X] [BorelSpace K] [BorelSpace X]
    [NormedAddCommGroup V] [NormedSpace ℂ V] [CompleteSpace V]
    (ν : Measure K) [IsFiniteMeasureOnCompacts ν] (μ : Measure X) [IsFiniteMeasureOnCompacts μ]
    (ψ : C(K, ℂ)) {f : X → ℂ} (hf : Continuous f) (hsupp : HasCompactSupport f)
    {v : X → V} (hv : Continuous v) {shift unshift : K → X → X}
    (hs : Continuous (Function.uncurry shift)) (hu : Continuous (Function.uncurry unshift))
    (hcancel : ∀ k x, unshift k (shift k x) = x) :
    (∫ x, (∫ k, ψ k * f (shift k x) ∂ν) • v x ∂μ) =
      ∫ k, ∫ x, (ψ k * f (shift k x)) • v x ∂μ ∂ν := by
  let F : K → X → V := fun k x => (ψ k * f (shift k x)) • v x
  have hF : Continuous F.uncurry :=
    ((ψ.continuous.comp continuous_fst).mul (hf.comp hs)).smul (hv.comp continuous_snd)
  let M := (fun p : K × X => (p.1, unshift p.1 p.2)) '' (univ ×ˢ tsupport f)
  have hM : IsCompact M := (isCompact_univ.prod hsupp).image (continuous_fst.prodMk hu)
  have hS : HasCompactSupport F.uncurry := by
    apply HasCompactSupport.of_support_subset_isCompact hM
    rintro ⟨k, x⟩ hx
    have hfx : f (shift k x) ≠ 0 := fun he => hx (by simp [F, Function.uncurry, he])
    exact ⟨(k, shift k x), ⟨mem_univ _, subset_tsupport _ hfx⟩, by simp only [hcancel]⟩
  calc
    _ = ∫ x, ∫ k, F k x ∂ν ∂μ := by
      simp_rw [F, integral_smul_const]
    _ = _ := (integral_integral_swap_of_hasCompactSupport hF hS).symm

private theorem integrated_convolveRight {χ : Subgroup.center G →* ℂˣ}
    [MeasurableSpace K₀] [BorelSpace K₀] [CompactSpace K₀] [SecondCountableTopology K₀]
    (ν : Measure K₀) [IsFiniteMeasure ν] (μ : Measure G₁) [IsHaarMeasure μ]
    (P : RealRepresentation.{u,v,w,h} D C) (ψ : C(K₀, ℂ))
    (f f' : TestFunction σ χ)
    (hleft : ∀ g : G, (∫ k, ψ k * f.toFun (k.val⁻¹ * g) ∂ν) = f.toFun g)
    (hright : f'.toFun = convolveRight ν ψ f.toFun) :
    ∃ B : P.Space →L[ℂ] P.Space, P.integratedTestFunction μ f' = (P.integratedTestFunction μ f).comp B ∧
      B.comp (P.integratedTestFunction μ f) = P.integratedTestFunction μ f := by
  let : Module.Finite ℚ A := D.finite_rat
  have : T2Space G := AlgebraInvolution.points_t2Space σ ℝ
  have : T2Space G₁ := t2Space_normOne σ
  have : IsMulRightInvariant μ := isMulRightInvariant_normOne D C μ
  let ι := compactToNormOne D C
  have hι : Continuous ι := continuous_subtype_val.subtype_mk _
  let κ : G₁ → ℂ := fun g => f.toFun g.val
  have hκ : Continuous κ := (continuous_of_isSmoothReal σ f.smooth).comp continuous_subtype_val
  let T := P.integratedTestFunction μ f
  have hP : Continuous fun p : K₀ × P.Space => P.action p.1.val p.2 :=
    P.continuous_action.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  let B := Langlands.Archimedean.compactAverage ν (A := fun k : K₀ => P.action k.val) hP ψ
  have hB (x : P.Space) : B x = ∫ k, ψ k • P.action k.val x ∂ν := rfl
  have hint (x : P.Space) : Integrable (fun k : K₀ => ψ k • P.action k.val x) ν :=
    (ψ.continuous.smul (hP.comp (continuous_id.prodMk continuous_const))).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  refine ⟨B, ?_, ?_⟩
  · ext x
    let v : G₁ → P.Space := fun g => P.action g.val x
    have hv : Continuous v := P.continuous_action.comp (continuous_subtype_val.prodMk continuous_const)
    let H : K₀ → G₁ → P.Space := fun k g => (ψ k * κ (g * (ι k)⁻¹)) • v g
    calc
      P.integratedTestFunction μ f' x = ∫ g : G₁, (∫ k, ψ k * κ (g * (ι k)⁻¹) ∂ν) • v g ∂μ := by
        rw [RealRepresentation.integratedTestFunction_apply, hright]
        rfl
      _ = ∫ k, ∫ g, H k g ∂μ ∂ν := integral_compact_translate ν μ ψ hκ f.compact hv
        (shift := fun k g => g * (ι k)⁻¹) (unshift := fun k g => g * ι k)
        (continuous_snd.mul (hι.comp continuous_fst).inv)
        (continuous_snd.mul (hι.comp continuous_fst)) (fun k g => inv_mul_cancel_right g (ι k))
      _ = T (B x) := by
        rw [hB, ← T.integral_comp_comm (hint x)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
        change (∫ g, H k g ∂μ) = T (ψ k • P.action k.val x)
        rw [map_smul]
        change (∫ g, H k g ∂μ) = ψ k • ∫ g : G₁, κ g • P.action g.val (P.action k.val x) ∂μ
        rw [← integral_smul, ← integral_mul_right_eq_self (H k) (ι k)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
        simp only [H, v, mul_inv_cancel_right, Subgroup.coe_mul, map_mul, mul_apply_eq_comp, smul_smul]
        rfl
  · ext x
    let v : G₁ → P.Space := fun g => P.action g.val x
    have hv : Continuous v := P.continuous_action.comp (continuous_subtype_val.prodMk continuous_const)
    let H : K₀ → G₁ → P.Space := fun k g => (ψ k * κ ((ι k)⁻¹ * g)) • v g
    change B (T x) = T x
    calc
      B (T x) = ∫ k, ∫ g, H k g ∂μ ∂ν := by
        rw [hB]
        refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
        change ψ k • P.action k.val (∫ g : G₁, κ g • v g ∂μ) = ∫ g, H k g ∂μ
        rw [← (P.action k.val).integral_comp_comm (integrable_testFunction_action D C P μ f x),
          ← integral_smul, ← integral_mul_left_eq_self (H k) (ι k)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun g => ?_)
        simp only [H, v, inv_mul_cancel_left, Subgroup.coe_mul, map_mul, mul_apply_eq_comp,
          _root_.map_smul, smul_smul]
        rfl
      _ = ∫ g : G₁, (∫ k, ψ k * κ ((ι k)⁻¹ * g) ∂ν) • v g ∂μ :=
        (integral_compact_translate ν μ ψ hκ f.compact hv
          (shift := fun k g => (ι k)⁻¹ * g) (unshift := fun k g => ι k * g)
          ((hι.comp continuous_fst).inv.mul continuous_snd)
          ((hι.comp continuous_fst).mul continuous_snd) (fun k g => mul_inv_cancel_left (ι k) g)).symm
      _ = T x := by
        change (∫ g : G₁, (∫ k, ψ k * f.toFun (k.val⁻¹ * g.val) ∂ν) • v g ∂μ) = _
        simp_rw [hleft]
        rfl

/-- Every left-finite Harris test has a bi-finite test with the same traces in the
inverse-central-character spectrum. Full central covariance is preserved. -/
def HarrisBiFiniteTestReductionStatement : Prop :=
  ∀ (χ : Subgroup.center G →* ℂˣ) (f : TestFunction σ χ), IsLeftCompactFinite D C f.toFun →
    ∃ f' : TestFunction σ χ,
      Langlands.Shimura.ClozelRealPlace.IsBiFinite K∞ f'.toFun ∧
      (IsCentrallyCovariant D f → IsCentrallyCovariant D f') ∧
      ∀ (μ : Measure G₁) [IsHaarMeasure μ] (P : RealRepresentation.{u,v,w,h} D C),
        HasCentralCharacter σ P.linearAction χ⁻¹ →
        ∀ z : ℂ, P.HasTrace μ f'.toFun z ↔ P.HasTrace μ f.toFun z

theorem harrisBiFiniteTestReduction : HarrisBiFiniteTestReductionStatement.{u,v,w,h} D C := by
  intro χ f hf
  let : Module.Finite ℚ A := D.finite_rat
  have : T2Space G := AlgebraInvolution.points_t2Space σ ℝ
  have : CompactSpace K₀ := compactSpace_harrisCompactFactor D C
  let : MeasurableSpace K₀ := borel K₀
  have : BorelSpace K₀ := ⟨rfl⟩
  let ν : Measure K₀ := haarMeasure ⊤
  have : IsHaarMeasure ν := isHaarMeasure_haarMeasure _
  have : IsMulRightInvariant ν := Langlands.CompactFactorization.isMulRightInvariant_of_compactSpace ν
  obtain ⟨ψ, f', hleft, hright, hfinite, hcov⟩ := exists_biFinite_convolution D C ν f hf
  refine ⟨f', hfinite, hcov, fun μ _ P hχ z => ?_⟩
  have : SecondCountableTopology G₁ := secondCountableTopology_normOne σ
  have hIncl : Topology.IsEmbedding (Subtype.val : G₁ → G) := Topology.IsEmbedding.subtypeVal
  have hι : Topology.IsEmbedding (compactToNormOne D C) :=
    hIncl.of_comp_iff.mp
      (show Topology.IsEmbedding (Subtype.val : K₀ → G) from Topology.IsEmbedding.subtypeVal)
  have : SecondCountableTopology K₀ := hι.secondCountableTopology
  obtain ⟨B, hT', hT⟩ := integrated_convolveRight D C ν μ P ψ f f' hleft hright
  have hclass := isTraceClass_integratedTestFunction_of_isFiniteVector D C f P μ hχ hf
  have hcyc := operatorTraceCyclicity P.Space P.Space (P.integratedTestFunction μ f) B
    (ContinuousLinearMap.id ℂ P.Space) hclass
  simp only [ContinuousLinearMap.comp_id, ContinuousLinearMap.id_comp, hT, ← hT'] at hcyc
  rw [hasTrace_iff_integratedTestFunction, hasTrace_iff_integratedTestFunction, ← hcyc.2.2]
  simp [hclass, hcyc.2.1]

end Langlands.Shimura.KottwitzReal
