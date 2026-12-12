import Langlands.Analysis.CompactManifoldVectorIntegral
import Langlands.Geometry.Manifold.ProductGroupDirectional
import Langlands.Representation.RealReductive.SmoothScalarRightAction
import Langlands.Algebra.EnvelopingTensorSection

/-! # Enveloping differentiation of compact integrals of smooth scalar functions -/

noncomputable section

set_option autoImplicit false

open MeasureTheory UniversalEnvelopingAlgebra
open Langlands.Analysis Langlands.Geometry.Manifold
open scoped ContDiff Manifold TensorProduct

universe u v x

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

local instance compactScalarNormedRing : NormedRing 𝔸 := moduleNormedRing 𝔸
local instance compactScalarNormedAlgebra : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
local instance compactScalarExpCharts : ChartedSpace R.lieAlgebra G := R.expChartedSpace
local instance compactScalarLieGroup : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞

local notation "I" => 𝓘(ℝ, R.lieAlgebra)
local notation "S" => R.smoothScalarFunctions
local notation "U" => UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra
local notation "D" => R.smoothScalarRightEnveloping

variable {X : Type x} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X) [IsFiniteMeasure μ] (a : C(X, ℂ)) (j : C(X, G))

/-- The first-variable section of a jointly smooth scalar function. -/
def smoothScalarFamilySection (f : G × G → ℂ)
    (hf : ContMDiff ((I).prod (I)) 𝓘(ℝ, ℂ) ∞ f) (b : G) : S :=
  ⟨fun g => f (g, b), hf.comp (contMDiff_id.prodMk contMDiff_const)⟩

/-- Integrate a jointly smooth family of scalar functions against a continuous
weight over a compact parameter space. -/
def smoothScalarCompactIntegral (f : G × G → ℂ)
    (hf : ContMDiff ((I).prod (I)) 𝓘(ℝ, ℂ) ∞ f) : S :=
  ⟨fun g => ∫ s, a s • f (g, j s) ∂μ,
    CompactManifoldVectorIntegral.contMDiff_weightedIntegral μ a j hf⟩

private theorem complexEnvelopingRealLeftInduction {T : U → Prop}
    (h1 : T 1) (hadd : ∀ a b, T a → T b → T (a + b))
    (hsmul : ∀ (c : ℂ) a, T a → T (c • a))
    (hgen : ∀ (Y : R.lieAlgebra) a, T a → T (ι ℂ ((1 : ℂ) ⊗ₜ[ℝ] Y) * a))
    (a : U) : T a := by
  have hcomplex (Y : R.complexLieAlgebra) : ∀ b, T b → T (ι ℂ Y * b) := by
    induction Y using TensorProduct.inductionOn with
    | tmul c Y =>
      intro b hb
      have he : c ⊗ₜ[ℝ] Y = c • ((1 : ℂ) ⊗ₜ[ℝ] Y) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [he, map_smul, smul_mul_assoc]
      exact hsmul c _ (hgen Y b hb)
    | add Y Z hY hZ =>
      intro b hb
      rw [map_add, add_mul]
      exact hadd _ _ (hY _ hb) (hZ _ hb)
  obtain ⟨t, rfl⟩ := RingCon.mkₐ_surjective (α := ℂ)
    (UniversalEnvelopingAlgebra.ringCon ℂ R.complexLieAlgebra) a
  let q := UniversalEnvelopingAlgebra.mkAlgHom ℂ R.complexLieAlgebra
  have hq (s : TensorAlgebra ℂ R.complexLieAlgebra) : ∀ b, T b → T (q s * b) := by
    induction s using TensorAlgebra.induction with
    | algebraMap c =>
      intro b hb
      rw [AlgHom.commutes, ← Algebra.smul_def]
      exact hsmul _ _ hb
    | «ι» Y => exact hcomplex Y
    | mul s t hs ht =>
      intro b hb
      rw [map_mul, mul_assoc]
      exact hs _ (ht _ hb)
    | add s t hs ht =>
      intro b hb
      rw [map_add, add_mul]
      exact hadd _ _ (hs _ hb) (ht _ hb)
  change T (q t)
  simpa only [mul_one] using hq t 1 h1

/-- Right enveloping differentiation commutes with compact integration of
a jointly smooth scalar family. -/
def SmoothScalarCompactIntegralStatement : Prop :=
  ∀ (f : G × G → ℂ) (hf : ContMDiff ((I).prod (I)) 𝓘(ℝ, ℂ) ∞ f) (u : U) (g : G),
    (D u (R.smoothScalarCompactIntegral μ a j f hf) : G → ℂ) g =
      ∫ s, a s • (D u (R.smoothScalarFamilySection f hf (j s)) : G → ℂ) g ∂μ

set_option maxHeartbeats 850000 in
theorem smoothScalarCompactIntegral_enveloping : SmoothScalarCompactIntegralStatement R μ a j := by
  intro f hf u g
  let I₀ := R.smoothScalarCompactIntegral μ a j
  let sectionAt := R.smoothScalarFamilySection
  let P (u : U) := ∃ (F : G × G → ℂ) (hF : ContMDiff ((I).prod (I)) 𝓘(ℝ, ℂ) ∞ F),
    (∀ b, sectionAt F hF b = D u (sectionAt f hf b)) ∧ I₀ F hF = D u (I₀ f hf)
  have hintegrable {F : G × G → ℂ} (hF : ContMDiff ((I).prod (I)) 𝓘(ℝ, ℂ) ∞ F) (g : G) :
      Integrable (fun s => a s • F (g, j s)) μ :=
    (a.continuous.smul (hF.continuous.comp (continuous_const.prodMk j.continuous)))
      |>.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hP : P u := by
    induction u using R.complexEnvelopingRealLeftInduction with
    | h1 => exact ⟨f, hf, fun _ => by rw [map_one, Module.End.one_apply],
        by rw [map_one, Module.End.one_apply]⟩
    | hadd u v hu hv =>
      obtain ⟨F, hF, hFs, hFi⟩ := hu
      obtain ⟨Q, hQ, hQs, hQi⟩ := hv
      refine ⟨F + Q, hF.add hQ, fun b => ?_, ?_⟩
      · rw [map_add, LinearMap.add_apply, ← hFs, ← hQs]
        rfl
      · rw [map_add, LinearMap.add_apply, ← hFi, ← hQi]
        apply Subtype.ext
        funext g
        change (∫ s, a s • (F (g, j s) + Q (g, j s)) ∂μ) = _
        simp only [smul_add]
        exact integral_add (hintegrable hF g) (hintegrable hQ g)
    | hsmul c u hu =>
      obtain ⟨F, hF, hFs, hFi⟩ := hu
      have hc : ContMDiff ((I).prod (I)) 𝓘(ℝ, ℂ) ∞ (c • F) :=
        ((ContinuousLinearMap.mul ℝ ℂ c).contDiff.contMDiff).comp hF
      refine ⟨c • F, hc, fun b => ?_, ?_⟩
      · rw [map_smul, LinearMap.smul_apply, ← hFs]
        rfl
      · rw [map_smul, LinearMap.smul_apply, ← hFi]
        apply Subtype.ext
        funext g
        change (∫ s, a s • c • F (g, j s) ∂μ) = c • ∫ s, a s • F (g, j s) ∂μ
        simp_rw [smul_comm (a _) c, integral_smul]
    | hgen Y u hu =>
      obtain ⟨F, hF, hFs, hFi⟩ := hu
      let Z := R.expChartLieEquiv Y
      let Q := groupDirectionalValue ((I).prod (I)) (Z, 0) F
      have hQ := contMDiff_groupDirectionalValue ((I).prod (I)) (Z, 0) hF
      have hsec (g b : G) : Q (g, b) =
          groupDirectionalValue I Z (fun h => F (h, b)) g :=
        groupDirectionalValue_prod_fst Z hF g b
      refine ⟨Q, hQ, fun b => ?_, ?_⟩
      · rw [map_mul, Module.End.mul_apply, ← hFs, R.smoothScalarRightEnveloping_real]
        exact Subtype.ext (funext fun g => hsec g b)
      · rw [map_mul, Module.End.mul_apply, ← hFi, R.smoothScalarRightEnveloping_real]
        apply Subtype.ext
        funext g
        let Fg (p : G × G) := F (g * p.1, p.2)
        have hFg : ContMDiff ((I).prod (I)) 𝓘(ℝ, ℂ) ∞ Fg :=
          hF.comp ((contMDiff_const.mul contMDiff_fst).prodMk contMDiff_snd)
        change (∫ s, a s • Q (g, j s) ∂μ) =
          groupDirectionalValue I Z (fun h => ∫ s, a s • F (h, j s) ∂μ) g
        simp_rw [hsec]
        exact (CompactManifoldVectorIntegral.mfderiv_weightedIntegral_apply μ a j hFg 1 Z).symm
  obtain ⟨F, hF, hFs, hFi⟩ := hP
  rw [← hFi]
  change (∫ s, a s • (sectionAt F hF (j s) : G → ℂ) g ∂μ) = _
  simp only [hFs, sectionAt]

end Langlands.RealReductive.RealReductiveGroup
