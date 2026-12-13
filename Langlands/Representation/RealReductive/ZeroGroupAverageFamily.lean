import Langlands.Representation.RealReductive.ZeroGroupKernelTransfer
import Langlands.Representation.RealReductive.ZeroGroupCentralSmoothing
import Langlands.Representation.RealReductive.ParabolicFamilyConstantTermProof

/-! # Projected differential families of averages -/

noncomputable section
set_option autoImplicit false

open MeasureTheory UniversalEnvelopingAlgebra Langlands.LinearLieGroup
open scoped Manifold ContDiff TensorProduct Langlands.RealReductive

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G) (hI : R.IsInnerType)

local notation "Ug" => UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra
local notation "S" => R.smoothScalarFunctions
local notation "D" => R.smoothScalarRightEnveloping
local notation "Q" => R.zeroDirectionMap hI
local notation "j" => R.zeroGroupToAlgebra

private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞

variable (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] {ψ : A → ℝ}

private theorem smoothAverage_equations (hψ : R.IsZeroKernel ψ) (f : S) :
    ∃ F : S, (∀ g : R.zeroGroup, (F : G → ℂ) g = zeroAverage μ (fun y => (f : G → ℂ) y) ψ g) ∧
      ∀ z : R.envelopingCenter, D (Q z.val) f = 0 → D (Q z.val) F = 0 := by
  let := R.t2Space
  let K := j ⁻¹' tsupport ψ
  have hK : IsCompact K := hψ.2
  let := isCompact_iff_compactSpace.mp hK
  let ν : Measure K := μ.comap Subtype.val
  have : IsFiniteMeasure ν := by
    constructor
    unfold ν
    rw [comap_subtype_coe_apply hK.measurableSet, Set.image_univ, Subtype.range_coe]
    exact hK.measure_lt_top
  let a : C(K, ℂ) := ⟨fun y => ψ (j y.val), hψ.continuous.comp continuous_subtype_val⟩
  let i : C(K, G) := ⟨fun y => y.val, continuous_subtype_val.comp continuous_subtype_val⟩
  obtain ⟨F,he,hz⟩ := R.exists_smoothIntegral_of_right_translates hI ν a i f
  refine ⟨F, fun g => ?_, fun z => hz ⟨_, R.zeroDirectionMap_mem_center hI z⟩⟩
  rw [he]
  let k (y : R.zeroGroup) := (ψ (j y) : ℂ) * (f : G → ℂ) (g * y : R.zeroGroup)
  change (∫ y : K, k y ∂ν) = ∫ y, k y ∂μ
  refine (integral_subtype_comap hK.measurableSet k).trans
    (setIntegral_eq_integral_of_forall_compl_eq_zero fun y hy => ?_)
  simp only [k, image_eq_zero_of_notMem_tsupport (show j y ∉ tsupport ψ from hy),
    Complex.ofReal_zero, zero_mul]

private def projectedFamily (F : S) : Ug →ₗ[ℂ] (R.zeroGroup → ℂ) where
  toFun b g := (D (Q b) F : G → ℂ) g
  map_add' a b := by rw [map_add, map_add, LinearMap.add_apply]; rfl
  map_smul' c b := by rw [map_smul, map_smul, LinearMap.smul_apply]; rfl

private theorem projectedFamily_one (F : S) (g : R.zeroGroup) :
    R.projectedFamily hI F 1 g = (F : G → ℂ) g := by
  change (D (Q 1) F : G → ℂ) g = _
  rw [map_one, map_one, Module.End.one_apply]

private theorem projectedFamily_gen (F : S) (X : R.lieAlgebra) (b : Ug) (g : R.zeroGroup) :
    R.projectedFamily hI F (ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] X) * b) g =
      (R.smoothScalarRightDerivative (R.zeroDirection hI X) (D (Q b) F) : G → ℂ) g := by
  change (D (Q (_ * b)) F : G → ℂ) g = _
  rw [map_mul, map_mul, Module.End.mul_apply, zeroDirectionMap_real, smoothScalarRightEnveloping_real]

private theorem projectedFamily_deriv (F : S) (X : R.lieAlgebra) (hX : X ∈ R.lieZeroGroup)
    (b : Ug) (g : R.zeroGroup) (s : ℝ) :
    HasDerivAt (fun t : ℝ => R.projectedFamily hI F b (g * ⟨R.exp (t • X), hX t⟩))
      (R.projectedFamily hI F (ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] X) * b) (g * ⟨R.exp (s • X), hX s⟩)) s := by
  rw [projectedFamily_gen, R.zeroDirection_eq hI hX]
  exact R.hasDerivAt_mul_exp_smul (R.hasDerivAt_smoothScalarRightDerivative X (D (Q b) F)) g s

open private complexEnvelopingRealLeftInduction from
  Langlands.Representation.RealReductive.SmoothScalarCompactIntegral

private theorem projectedFamily_decay (d : R.IwasawaCoordinates) {f : R.zeroGroup → ℂ}
    (hf : Continuous f) (hb : RapidXiDecay d f) (F : S)
    (hF : (fun g : R.zeroGroup => (F : G → ℂ) g) ∈ zeroAverageSpan μ f) (b : Ug) :
    RapidXiDecay d (R.projectedFamily hI F b) := by
  have hm : R.projectedFamily hI F b ∈ zeroAverageSpan μ f := by
    induction b using complexEnvelopingRealLeftInduction R with
    | h1 => simpa only [show R.projectedFamily hI F 1 = _ from funext (R.projectedFamily_one hI F)] using hF
    | hadd a b ha hb => rw [map_add]; exact Submodule.add_mem _ ha hb
    | hsmul c b ih => rw [map_smul]; exact Submodule.smul_mem _ c ih
    | hgen X b ih =>
      obtain ⟨k,hk,hdk⟩ := (zeroAverageSpan_facts μ hI hf hb ih _ (R.zeroDirection_mem hI X)).2
      suffices R.projectedFamily hI F (ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] X) * b) = k by rwa [this]
      funext g
      rw [projectedFamily_gen]
      exact (R.hasDerivAt_smoothScalarRightDerivative (R.zeroDirection hI X) (D (Q b) F) g).unique
        (hdk g)
  exact (zeroAverageSpan_facts μ hI hf hb hm _ (R.zeroDirection_mem hI 0)).1

/-- The constant term of every smooth compact average vanishes. -/
theorem integral_nilradical_zeroAverage (P : ParabolicPair R)
    (hXi : ConstantTermXiEstimateStatement.{u,v}) (d : R.IwasawaCoordinates)
    [MeasurableSpace P.nilradicalSubgroup] [BorelSpace P.nilradicalSubgroup]
    (μN : Measure P.nilradicalSubgroup) [μN.IsHaarMeasure]
    (f : S) (I : Ideal R.envelopingCenter) (hfin : Module.Finite ℂ (R.envelopingCenter ⧸ I))
    (hZ : ∀ z ∈ I, D (Q z.val) f = 0) (hb : RapidXiDecay d (fun y : R.zeroGroup => (f : G → ℂ) y))
    (H : P.splitZeroPart) (hH : H ≠ 0) (m : P.leviGroup.zeroGroup) (Y : P.splitZeroPart)
    (hψ : R.IsZeroKernel ψ) :
    ∫ n, zeroAverage μ (fun y => (f : G → ℂ) y) ψ (P.nilradicalTranslate m Y n) ∂μN = 0 := by
  obtain ⟨F,he,hz⟩ := R.smoothAverage_equations hI μ hψ f
  have hcont (w : S) : Continuous (fun g : R.zeroGroup => (w : G → ℂ) g) :=
    (show ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ (w : G → ℂ) from w.2).continuous.comp
      continuous_subtype_val
  have hD (z : R.envelopingCenter) (hi : z ∈ I) (b : Ug) : R.projectedFamily hI F (z.val * b) = 0 := by
    funext g
    change (D (Q (z.val * b)) F : G → ℂ) g = 0
    rw [← Subalgebra.mem_center_iff.mp z.2 b, map_mul, map_mul, Module.End.mul_apply,
      hz z (hZ z hi), map_zero]
    rfl
  have hm := R.projectedFamily_decay hI μ d (hcont f) hb F
    (Submodule.subset_span ⟨ψ,hψ,funext he⟩)
  have h := (P.parabolicFamilyConstantTerm hXi hI d μN I hfin (R.projectedFamily hI F) hD
    (fun b => hcont (D (Q b) F)) hm (R.projectedFamily_deriv hI F) H hH 1 m Y).2
  simpa only [R.projectedFamily_one, he] using h

end Langlands.RealReductive.RealReductiveGroup
