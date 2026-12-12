import Langlands.Algebra.HarishChandra.SplitCartanWeyl
import Langlands.Representation.Archimedean.CartanRadialChamber
import Langlands.Representation.Archimedean.CartanRadialWeyl
import Langlands.Representation.Archimedean.HarishChandraRegularEigenfunction

/-! # The Weyl orbit expansion of an eigendistribution on a regular Cartan chamber -/

set_option autoImplicit false

noncomputable section

open Filter Langlands.Analysis Langlands.Geometry.Manifold MeasureTheory
open scoped ContDiff Manifold TensorProduct Topology

namespace Langlands.Archimedean

open Langlands.Algebra.HarishChandra

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  [Group G] [TopologicalSpace G] [T2Space G] [SecondCountableTopology G]
  [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G] [MeasurableSpace G] [BorelSpace G]

local notation "I" => 𝓘(ℝ, E)
local notation "J" => 𝓘(ℝ, F)
local notation "𝔤ℂ" => ComplexGroupLieAlgebra I G
local notation "U" => UniversalEnvelopingAlgebra ℂ 𝔤ℂ
local notation "Z" => Subalgebra.center ℂ U
local notation "Fℂ" => ℂ ⊗[ℝ] F
local notation "Test" => ManifoldTestFunction I G
local notation "Reg" => Set.ofPred (IsHarishChandraRegular (G := G) I)

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

/-- A continuous Haar representative of an invariant distribution is constant
on each conjugacy class in the regular set. -/
theorem IsConjugationInvariantDistribution.haarRepresentative_conjugation_eq
    (hG : IsHarishChandraClass (G := G) I) (μ : Measure G) [μ.IsHaarMeasure]
    {T : Test →ₗ[ℂ] ℂ} (hT : IsConjugationInvariantDistribution I T)
    {Θ : G → ℂ} (hΘ : ContinuousOn Θ Reg)
    (hrep : ∀ φ : Test, Integrable (fun g => φ.val g * Θ g) μ ∧
      T φ = ∫ g, φ.val g * Θ g ∂μ)
    (g y : G) (hg : g ∈ Reg) (hy : y * g * y⁻¹ ∈ Reg) :
    Θ (y * g * y⁻¹) = Θ g := by
  let : IsTopologicalGroup G := topologicalGroup_of_lieGroup I ∞
  let : LocallyCompactSpace E := ModelWithCorners.locallyCompactSpace I
  let : LocallyCompactSpace G := ChartedSpace.locallyCompactSpace E G
  let k := (Homeomorph.mulLeft y).trans (Homeomorph.mulRight y⁻¹)
  have hμ : MeasurePreserving k μ μ :=
    ⟨k.continuous.measurable, map_conjugation_eq_of_harishChandraClass I hG μ y⟩
  have htest (φ : Test) : Integrable (fun x => φ.val x * Θ (k x)) μ ∧
      (∫ x, φ.val x * Θ (k x) ∂μ) = ∫ x, φ.val x * Θ x ∂μ := by
    let ψ := conjugateManifoldTest I y⁻¹ φ
    have hψ (x : G) : ψ.val (k x) = φ.val x := by
      change φ.val (y⁻¹ * (y * x * y⁻¹) * (y⁻¹)⁻¹) = φ.val x
      simp [mul_assoc]
    constructor
    · simpa only [Function.comp_def, hψ] using
        hμ.integrable_comp_of_integrable (hrep ψ).1
    · calc
        _ = ∫ x, ψ.val x * Θ x ∂μ := by
          simpa only [hψ] using hμ.integral_comp k.measurableEmbedding (fun x => ψ.val x * Θ x)
        _ = T ψ := (hrep ψ).2.symm
        _ = T φ := hT.2 y⁻¹ φ
        _ = _ := (hrep φ).2
  let O := Reg ∩ k ⁻¹' Reg
  have hregOpen : IsOpen Reg := isOpen_setOf_isHarishChandraRegular I
  have hO : IsOpen O := hregOpen.inter (hregOpen.preimage k.continuous)
  have h₁ : ContinuousOn (Θ ∘ k) O :=
    hΘ.comp k.continuous.continuousOn (fun _ hx => hx.2)
  have h₂ : ContinuousOn Θ O := hΘ.mono (fun _ hx => hx.1)
  have hae : ∀ᵐ x ∂μ, x ∈ O → ((Θ ∘ k) - Θ) x = 0 := by
    apply hO.ae_eq_zero_of_integral_contMDiff_smul_eq_zero I
      ((h₁.sub h₂).locallyIntegrableOn hO.measurableSet)
    intro f hf hs _
    let φ : Test := ⟨fun x => (f x : ℂ), Complex.ofRealCLM.contDiff.contMDiff.comp hf,
      hs.comp_left Complex.ofReal_zero⟩
    simp only [Pi.sub_apply, Complex.real_smul, mul_sub, Function.comp_apply]
    change (∫ x, φ.val x * Θ (k x) - φ.val x * Θ x ∂μ) = 0
    rw [integral_sub (htest φ).1 (hrep φ).1, (htest φ).2, sub_self]
  exact Measure.eqOn_open_of_ae_eq
    ((ae_restrict_iff' hO.measurableSet).mpr (hae.mono fun _ hx hxO => sub_eq_zero.mp (hx hxO)))
    hO h₁ h₂ (show g ∈ O from ⟨hg, hy⟩)

variable {H : LieSubalgebra ℂ (ComplexGroupLieAlgebra (𝓘(ℝ, E)) G)} {X : H}

/-- The left action on tests gives the specified central scalars in the
distribution pairing. -/
def HasDistributionCentralCharacter (T : Test →ₗ[ℂ] ℂ) (ξ : Z → ℂ) : Prop :=
  ∀ (z : Z) (φ : Test), T (leftRegularTestEnvelopingAction I z.val φ) = ξ z * T φ

/-- In a translated regular Cartan chamber, the denominator times the Haar
representative has a finite exponential expansion at the Weyl orbit of its
regular infinitesimal parameter. -/
theorem exists_sum_exp_of_cartanRadialDistribution
    (hC : IsSplitCartan H) (hX : IsRealRegular H X)
    (B : SortedWeightBasis H X) (C : WeightBasis H)
    (χ : F → G) (hχ : ContMDiff J I ∞ χ) (h₀ : χ 0 = 1)
    (hadd : ∀ x y, χ (x + y) = χ x * χ y)
    (e : Fℂ ≃ₗ[ℂ] H)
    (he : ∀ v, ((sliceTangent χ).toLinearMap.baseChange ℂ) v = (e v : 𝔤ℂ))
    (b : G) (a : Fin B.n → ℂ) {V : Set F} (hV : IsOpen V) (hconn : IsPreconnected V)
    (hreg : ∀ x ∈ V, IsHarishChandraRegular I (b * χ x))
    (ha : ∀ x ∈ V, ∀ i, cartanSliceTwist B e a x i = 1 → realWeight B.w X i = 0)
    (hAdH : ∀ x ∈ V, ∀ h : H, complexGroupAdjoint I (b * χ x) (h : 𝔤ℂ) = h)
    (hAd : ∀ x ∈ V, ∀ i,
      complexGroupAdjoint I (b * χ x) (B.b i) = cartanSliceTwist B e a x i • B.b i)
    (hG : IsHarishChandraClass (G := G) I)
    (μ : Measure G) [μ.IsHaarMeasure] (hright : μ.IsMulRightInvariant)
    (T : Test →ₗ[ℂ] ℂ) (hT : IsConjugationInvariantDistribution I T)
    (Θ : G → ℂ) (hΘ : ContinuousOn Θ Reg)
    (hrep : ∀ φ : Test, Integrable (fun g => φ.val g * Θ g) μ ∧
      T φ = ∫ g, φ.val g * Θ g ∂μ)
    (ν : H →ₗ[ℂ] ℂ) (hν : Function.Injective fun w : rootReflectionGroup H => w.val ν)
    (hcentral : HasDistributionCentralCharacter T
      (highestWeightVermaCentralCharacter hC hX (ν - C.rho X))) :
    ∃ c : rootReflectionGroup H → ℂ,
      Set.EqOn (fun x => cartanChamberDenominator B (C.rho X) e a x * Θ (b * χ x))
        (fun x => ∑ᶠ w, c w * Complex.exp (cartanSliceWeylRate e ν w x)) V := by
  let : Finite (rootReflectionGroup H) := hC.finite_rootReflectionGroup
  let : Fintype (rootReflectionGroup H) := Fintype.ofFinite _
  let ξ := SymmetricAlgebra.lift (e.dualMap ν)
  have hEigen : IsHarishChandraInvariantEigendistribution I T := by
    refine ⟨hT, fun z hz => ?_⟩
    let z₀ : Z := ⟨z, Subalgebra.mem_center_iff.mpr fun u => (hz u).symm⟩
    exact ⟨_, hcentral z₀⟩
  have hLocal (x : F) (hx : x ∈ V) : ∃ f : Test,
      (f : G → ℂ) =ᶠ[𝓝 (b * χ x)] Θ ∧
      IsConjugationInvariantNear (f : G → ℂ) (b * χ x) ∧
      ∀ z : Z, rightEnvelopingEvaluation (b * χ x) f z.val =
        ξ (cartanRadialSymbol B (C.rho X) e z) * (f : G → ℂ) (b * χ x) := by
    obtain ⟨O, hxO, hO, f, hf, heigen⟩ :=
      harishChandraRegularEigenfunction μ hG hright T Θ hEigen hΘ hrep (b * χ x) (hreg x hx)
    refine ⟨f, ?_, ⟨O, O.isOpen, hxO, ?_⟩, ?_⟩
    · filter_upwards [O.isOpen.mem_nhds hxO] with g hg
      exact hf hg
    · intro g y hg hy
      rw [hf hy, hf hg]
      exact hT.haarRepresentative_conjugation_eq hG μ hΘ hrep g y (hO hg) (hO hy)
    · intro z
      have hξ : ξ (cartanRadialSymbol B (C.rho X) e z) =
          highestWeightVermaCentralCharacter hC hX (ν - C.rho X) z :=
        eval_cartanRadialSymbol B hC hX (C.rho X) ν e z
      rw [hξ]
      exact heigen z.val _ (fun u => (Subalgebra.mem_center_iff.mp z.property u).symm)
        (hcentral z) hxO
  obtain ⟨c, hc⟩ := exists_sum_exp_of_cartanRadialEquations B hC hX (C.rho X)
    χ hχ h₀ hadd e he b a hV hconn ha hAdH hAd (cartanSliceWeylAction e) ξ
    (cartanSliceWeylRate e ν) (cartanSliceWeylRate_injective e ν hν)
    (eval_cartanSliceWeylAction_generator e ν)
    (exists_cartanRadialSymbol_of_weylInvariant hC hX B C e) Θ hLocal
  exact ⟨c, fun x hx => by simpa only [finsum_eq_sum_of_fintype] using hc hx⟩

end Langlands.Archimedean
