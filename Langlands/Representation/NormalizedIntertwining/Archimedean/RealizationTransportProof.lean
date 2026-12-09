import Langlands.Representation.NormalizedIntertwining.Archimedean.RealizationTransportStatement
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealizationCompactTests
import Langlands.Representation.NormalizedIntertwining.Archimedean.RealizationIntegralFubini
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviCompactSeparation

/-! # Realization transport for the archimedean standard intertwining integral -/

noncomputable section

open MeasureTheory
open scoped ContDiff Manifold Matrix.Norms.Operator TensorProduct

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.Archimedean Langlands.GeneralLinear Langlands.HarmonicAnalysis
open Langlands.CompactRepresentativeWeights FiniteVectors Stages BlockUniformGrowth

set_option backward.isDefEq.respectTransparency false

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N} {π : Blocks F B}
  {s : Fin B.length → ℂ} {ρ : LeviCoefficients π →ₗ[ℂ] (B.Levi F → ℂ)}
  {σ : Equiv.Perm (Fin B.length)}

local notation "GL" => Langlands.GeneralLinear
local notation "K[" n "," R "]" => Matrix.unitaryGroup (Fin n) R
local notation "Y" => (InversionCoordinates B σ → F)
local notation "xg" x:max g:max => (weylRepresentative F B σ)⁻¹ * inversionRadical F B σ x * g
local notation "μx" μ:max => (Measure.pi (fun _ : InversionCoordinates B σ => μ))

private theorem slice_transportRealization_at_compact (hρ : IsLeviRealization ρ)
    (f : inducedKFinite π s) (k : unitaryCompact F N) (m : B.Levi F) :
    slice B s (transportRealization s ρ f) k.val m = ρ (leviTensorSlice s k f) m := by
  have h := transportRealization_parabolic hρ f (B.leviInParabolic F m) k
  rw [B.leviInParabolic_val, B.leviProjection_section] at h
  rw [slice, h, ← mul_assoc, inv_mul_cancel₀ (inducingCharacter_ne_zero s m), one_mul]

variable [MeasurableSpace F] [BorelSpace F]

set_option maxHeartbeats 1500000 in
private theorem inversionIntegral_eq_transport_at_levi_compact
    (μ : AdditiveHaarMeasure F)
    {A : InducedMap π s (permutedBlocks σ π) (permutedParameter σ s)}
    (hadm : ∀ i, IsAdmissibleGKModule (π i).gkRep) (hρ : IsLeviRealization ρ)
    (hA : IsIntertwiningIntegral μ σ π s A) (f : inducedKFinite π s)
    (hI : ∀ g : GL N F, Integrable (fun x : Y => transportRealization s ρ f (xg x g)) (μx μ.measure))
    (k : unitaryCompact F N) (m : B.Levi F) :
    inversionIntegral B σ μ.measure (transportRealization s ρ f)
        ((permutedShape B σ).leviEmbedding F (reindexLevi B σ m) * k.val) =
      transportRealization (permutedParameter σ s) (permutedRealization σ ρ) (A.val f)
        ((permutedShape B σ).leviEmbedding F (reindexLevi B σ m) * k.val) := by
  classical
  let shape := permutedShape B σ
  let s' := permutedParameter σ s
  let H := transportRealization s ρ f
  let H₀ : GL N F → ℂ := f.val
  let out := A.val f
  let e : LeviCoefficients π ≃ₗ[ℂ] LeviCoefficients (permutedBlocks σ π) :=
    PiTensorProduct.reindex ℂ (fun i => (π i).KFinite) σ
  let v := e.symm (leviTensorSlice s' k out)
  let J (u : B.Levi F) := slice shape s' (inversionIntegral B σ μ.measure H) k.val (reindexLevi B σ u)
  have hJslice (E : LeviCoefficients π →ₗ[ℂ] (B.Levi F → ℂ)) (hE : IsLeviRealization E)
      (u : B.Levi F) :
      slice shape s' (transportRealization s' (permutedRealization σ E) out)
        k.val (reindexLevi B σ u) = E v u := by
    rw [slice_transportRealization_at_compact (hE.permuted σ)]
    have hv : e v = leviTensorSlice s' k out := e.apply_symm_apply _
    rw [← hv]
    exact permutedRealization_apply_reindex σ v u
  have hbase (u : B.Levi F) :
      slice shape s' (inversionIntegral B σ μ.measure H₀) k.val (reindexLevi B σ u) =
        leviTensorMap π v u := by
    have hAf : inversionIntegral B σ μ.measure H₀ = (out.val : GL N F → ℂ) :=
      funext fun g => (hA f g).2
    rw [hAf]
    simpa only [permutedRealization_leviTensorMap, transportRealization_leviTensorMap] using
      hJslice _ (isLeviRealization_leviTensorMap π) u
  let : ∀ n : ℕ, MeasurableSpace (K[n, F]) := fun _ => borel _
  let : ∀ n : ℕ, BorelSpace (K[n, F]) := fun _ => ⟨rfl⟩
  let : ∀ n : ℕ, CompactSpace (K[n, F]) := fun _ => compactSpace_unitaryMatrices
  let : BorelSpace (LeviUnitary F B) :=
    @Pi.borelSpace (Fin B.length) (fun i => K[B.size i, F]) inferInstance
      (fun i => inferInstanceAs (TopologicalSpace (K[B.size i, F])))
      (fun i => inferInstanceAs (MeasurableSpace (K[B.size i, F])))
      (fun i => inferInstanceAs (SecondCountableTopology (K[B.size i, F])))
      (fun i => inferInstanceAs (BorelSpace (K[B.size i, F])))
  let ν (i : Fin B.length) : Measure (K[B.size i, F]) := Measure.haarMeasure ⊤
  let : ∀ i, (ν i).IsMulLeftInvariant := fun _ => Measure.isMulLeftInvariant_haarMeasure _
  let : ∀ i, (ν i).IsOpenPosMeasure := fun i =>
    inferInstanceAs (Measure.haarMeasure
      (⊤ : TopologicalSpace.PositiveCompacts (K[B.size i, F]))).IsOpenPosMeasure
  let : ∀ i, IsProbabilityMeasure (ν i) := fun i => ⟨by
    simpa only [TopologicalSpace.PositiveCompacts.coe_top] using
      (Measure.haarMeasure_self (K₀ := (⊤ : TopologicalSpace.PositiveCompacts (K[B.size i, F]))))⟩
  have hct (u : B.Levi F) : Continuous fun q : LeviUnitary F B => u * unitaryLevi q :=
    continuous_const.mul continuous_unitaryLevi
  have hH : Continuous H := (contMDiff_transportRealization hρ f).continuous
  obtain ⟨M, hM, hb⟩ := exists_integrable_normalizedInversion_majorant μ.measure hρ f hI k m
  have hJ : Continuous fun q : LeviUnitary F B => J (m * unitaryLevi q) := by
    refine (continuous_integral_of_slice_bound
      (continuous_normalizedInversionIntegrand s hH k.val (hct m)) hM hb).congr ?_
    exact fun q => integral_normalizedInversionIntegrand μ.measure s H k.val (m * unitaryLevi q)
  let φ : C(LeviUnitary F B, ℂ) :=
    ⟨fun q => J (m * unitaryLevi q) - ρ v (m * unitaryLevi q),
      hJ.sub ((hρ.1 v).continuous.comp (hct m))⟩
  have htest (c : ∀ i, C(K[B.size i, F], ℂ)) (hc : ∀ i, IsFiniteVector leftRegular (c i)) :
      (∫ q, compactProductWeight c q * J (m * unitaryLevi q) ∂(Measure.pi ν)) =
        leviCompactTest ν c (ρ v) m 1 := by
    obtain ⟨d, pts, b, hexpand⟩ := exists_leviCompactTest_expansion ν c hadm hc
    let w := compactProductWeight c
    let β (G : GL N F → ℂ) (u : B.Levi F) (x : Y) :=
      ∫ q, w q * slice B s G (xg x k.val) (u * unitaryLevi q) ∂(Measure.pi ν)
    have hswap (E : LeviCoefficients π →ₗ[ℂ] (B.Levi F → ℂ)) (hE : IsLeviRealization E)
        (hIE : ∀ g : GL N F, Integrable (fun x : Y => transportRealization s E f (xg x g))
          (μx μ.measure)) (u : B.Levi F) :
        Integrable (β (transportRealization s E f) u) (μx μ.measure) ∧
          (∫ q, w q * slice shape s' (inversionIntegral B σ μ.measure (transportRealization s E f))
            k.val (reindexLevi B σ (u * unitaryLevi q)) ∂(Measure.pi ν)) =
            ∫ x, β (transportRealization s E f) u x ∂(μx μ.measure) := by
      obtain ⟨M', hM', hb'⟩ := exists_integrable_normalizedInversion_majorant μ.measure hE f hIE k u
      exact integral_inversionSlice_compact_exchange μ.measure (Measure.pi ν) s
        (contMDiff_transportRealization hE f).continuous k.val (hct u) w.continuous hM' hb'
    have hswap₀ (u : B.Levi F) :
        Integrable (β H₀ u) (μx μ.measure) ∧ leviCompactTest ν c (leviTensorMap π v) u 1 =
          ∫ x, β H₀ u x ∂(μx μ.measure) := by
      have h := hswap _ (isLeviRealization_leviTensorMap π) (fun g => by
        simpa only [transportRealization_leviTensorMap] using (hA f g).1) u
      rw [transportRealization_leviTensorMap] at h
      refine ⟨h.1, ?_⟩
      calc
        _ = ∫ q, w q * slice shape s' (inversionIntegral B σ μ.measure H₀)
            k.val (reindexLevi B σ (u * unitaryLevi q)) ∂(Measure.pi ν) := by
          simp only [leviCompactTest, mul_one]
          exact integral_congr_ae (Filter.Eventually.of_forall fun q =>
            congrArg (w q * ·) (hbase (u * unitaryLevi q)).symm)
        _ = _ := h.2
    have hβ (x : Y) : β H m x = ∑ j, ρ (b j) m * β H₀ (pts j) x := by
      let g := xg x k.val
      let p := iwasawaParabolic B g
      let k' := iwasawaCompact B g
      let a := B.leviProjection F p
      let v' := leviTensorSlice s k' f
      have hslice (E : LeviCoefficients π →ₗ[ℂ] (B.Levi F → ℂ))
          (hE : IsLeviRealization E) (u : B.Levi F) :
          β (transportRealization s E f) u x =
            inducingCharacter B s a * leviCompactTest ν c (E v') u a := by
        change (∫ q, w q * slice B s (transportRealization s E f) g (u * unitaryLevi q)
          ∂(Measure.pi ν)) = _
        rw [leviCompactTest, ← integral_const_mul]
        refine integral_congr_ae (Filter.Eventually.of_forall fun q => ?_)
        change w q * slice B s (transportRealization s E f) g (u * unitaryLevi q) =
          inducingCharacter B s a * (w q * E v' (u * unitaryLevi q * a))
        have hg : g = p.val * k'.val := iwasawa_eq B g
        rw [hg, slice_transportRealization_parabolic hE]
        exact mul_left_comm _ _ _
      have hslice₀ (u : B.Levi F) :
          β H₀ u x = inducingCharacter B s a * leviCompactTest ν c (leviTensorMap π v') u a := by
        simpa only [transportRealization_leviTensorMap] using
          hslice _ (isLeviRealization_leviTensorMap π) u
      change β (transportRealization s ρ f) m x = _
      rw [hslice ρ hρ m, hexpand ρ hρ v' m a, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ => by rw [hslice₀]; exact mul_left_comm _ _ _
    calc
      _ = ∫ x, β H m x ∂(μx μ.measure) := (hswap ρ hρ hI m).2
      _ = ∫ x, ∑ j, ρ (b j) m * β H₀ (pts j) x ∂(μx μ.measure) :=
        integral_congr_ae (Filter.Eventually.of_forall hβ)
      _ = ∑ j, ρ (b j) m * leviCompactTest ν c (leviTensorMap π v) (pts j) 1 := by
        rw [integral_finsetSum _ (fun j _ => (hswap₀ (pts j)).1.const_mul (ρ (b j) m))]
        simp_rw [integral_const_mul, ← fun j => (hswap₀ (pts j)).2]
      _ = _ := (hexpand ρ hρ v m 1).symm
  have hz : φ 1 = 0 := by
    refine eq_zero_of_integral_compactProductWeight ν φ (fun c hc => ?_) 1
    have hiJ : Integrable (fun q => compactProductWeight c q * J (m * unitaryLevi q)) (Measure.pi ν) :=
      ((compactProductWeight c).continuous.mul hJ).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hiρ : Integrable (fun q => compactProductWeight c q * ρ v (m * unitaryLevi q))
        (Measure.pi ν) :=
      Continuous.integrable_of_hasCompactSupport
        ((compactProductWeight c).continuous.mul ((hρ.1 v).continuous.comp (hct m)))
        (HasCompactSupport.of_compactSpace _)
    change (∫ q, compactProductWeight c q *
      (J (m * unitaryLevi q) - ρ v (m * unitaryLevi q)) ∂(Measure.pi ν)) = 0
    simp_rw [mul_sub]
    rw [integral_sub hiJ hiρ, htest c hc]
    simp only [leviCompactTest, mul_one, sub_self]
  have hm : J m = ρ v m := by
    have hone : unitaryLevi (1 : LeviUnitary F B) = 1 := funext fun _ => map_one Unitary.toUnits
    simpa only [φ, ContinuousMap.coe_mk, hone, mul_one, sub_eq_zero] using hz
  have heq := hm.trans (hJslice ρ hρ m).symm
  exact mul_left_cancel₀ (inv_ne_zero (inducingCharacter_ne_zero s' (reindexLevi B σ m))) heq

/-- The convergent standard intertwining integral commutes with every smooth realization
of the admissible inducing Levi module. -/
theorem realizationTransport : RealizationTransportStatement := by
  intro F _ _ _ N B μ σ π s A ρ hadm hρ hA f hI g
  let shape := permutedShape B σ
  let p := iwasawaParabolic shape g
  let k := iwasawaCompact shape g
  obtain ⟨u, hu, hp⟩ := LeviTensor.eq_unipotent_mul_leviEmbedding p
  obtain ⟨m, hm⟩ := (reindexLevi B σ).surjective (shape.leviProjection F p)
  have hg : g = u * (shape.leviEmbedding F (reindexLevi B σ m) * k.val) := by
    calc
      g = p.val * k.val := iwasawa_eq shape g
      _ = _ := by rw [hp, ← hm, mul_assoc]
  change inversionIntegral B σ μ.measure (transportRealization s ρ f) g = _
  rw [hg, inversionIntegral_targetRadical_mul B σ μ.measure
    (contMDiff_transportRealization hρ f).continuous
    (fun _ hu g => transportRealization_unipotent hρ f hu g) hu,
    transportRealization_unipotent (hρ.permuted σ) (A.val f) hu]
  exact inversionIntegral_eq_transport_at_levi_compact μ hadm hρ hA f hI k m

end Langlands.NormalizedIntertwining.Archimedean
