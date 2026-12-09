import Langlands.Representation.NormalizedIntertwining.Archimedean.JointRealizationTransport
import Langlands.Representation.NormalizedIntertwining.Archimedean.IntertwiningMajorantIntegrabilityProof
import Langlands.Representation.NormalizedIntertwining.Archimedean.BlockCompactInterpolation
import Langlands.Representation.NormalizedIntertwining.Archimedean.ExchangeIdentity
import Langlands.Analysis.FiniteDimensionalInterpolation
import Langlands.Representation.NormalizedIntertwining.Archimedean.CompositionGrowth

/-! # Integrability of intertwining integrands of transports of moderate growth

A Levi realization of moderate growth with exponent `c₀` transports sections of `I(π, s)` to
functions dominated by `|χ_s(m)| ‖m‖^{c₀}` on `m u k`. The majorant integrability of the
intertwining integrals then gives integrable intertwining integrands once the real parts of the
parameters are far enough apart on the inversions of `σ`. -/

noncomputable section

open MeasureTheory
open scoped NNReal Matrix.Norms.Operator

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.HarmonicAnalysis FiniteVectors

section OnePlace

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N} {π : Blocks F B}
  {s : Fin B.length → ℂ}

/-- **Moderate growth** of a Levi realization with exponent `c₀`: every vector is realized by a
function bounded by a multiple of the `c₀`-th power of the height of the embedded Levi
element. -/
def IsModerateRealization (ρ : LeviCoefficients π →ₗ[ℂ] (B.Levi F → ℂ)) (c₀ : ℝ) : Prop :=
  ∀ v : LeviCoefficients π, ∃ C : ℝ, ∀ m : B.Levi F,
    ‖ρ v m‖ ≤ C * unitHeight (A := Matrix (Fin N) (Fin N) F) (B.leviEmbedding F m) ^ c₀

/-- A transport through a realization of moderate growth is dominated on `m u k` by a multiple
of `|χ_s(m)| ‖m‖^{c₀}`, uniformly in the unitary factor `k`. -/
theorem exists_norm_transportRealization_le {ρ : LeviCoefficients π →ₗ[ℂ] (B.Levi F → ℂ)}
    (hρ : IsLeviRealization ρ) {c₀ : ℝ} (hmod : IsModerateRealization ρ c₀)
    (f : inducedKFinite π s) :
    ∃ C : ℝ, ∀ (m : B.Levi F) (u : Langlands.GeneralLinear N F), u ∈ B.unipotentSubgroup F →
      ∀ k ∈ unitaryCompact F N,
        ‖transportRealization s ρ f (B.leviEmbedding F m * u * k)‖ ≤
          C * (‖inducingCharacter B s m‖ *
            unitHeight (A := Matrix (Fin N) (Fin N) F) (B.leviEmbedding F m) ^ c₀) := by
  classical
  let : CompactSpace (Matrix.unitaryGroup (Fin N) F) := compactSpace_unitaryMatrices
  let T := transportRealization s ρ
  let H := T f
  let R (k : Matrix.unitaryGroup (Fin N) F) : Langlands.GeneralLinear N F → ℂ :=
    fun h => H (h * Unitary.toUnits k)
  let S := Submodule.span ℂ (Set.range R)
  let E := orbitSpan (inducedRep π s) f
  have : FiniteDimensional ℂ E := kFiniteRep_isFiniteVector _ _ f
  have hS : S ≤ E.map T := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨k, rfl⟩
    let k' : unitaryCompact F N := ⟨Unitary.toUnits k, k.2⟩
    have hk : compactToUnitary k' = k := Subtype.ext rfl
    exact ⟨inducedRep π s k f, action_mem_orbitSpan _ _ _, funext fun h => by
      rw [← hk]
      exact transportRealization_inducedRep hρ f k' h⟩
  have : FiniteDimensional ℂ S :=
    Module.Finite.of_injective (Submodule.inclusion hS) (Submodule.inclusion_injective hS)
  obtain ⟨d, pts, ℓ, hℓ, hinterp⟩ := Langlands.Analysis.exists_interpolation S
  let X (m : B.Levi F) : ℝ := ‖inducingCharacter B s m‖ *
    unitHeight (A := Matrix (Fin N) (Fin N) F) (B.leviEmbedding F m) ^ c₀
  have hspan (l : Langlands.GeneralLinear N F → ℂ) (hl : l ∈ S) :
      ∃ C : ℝ, ∀ (m : B.Levi F) (u : Langlands.GeneralLinear N F),
        u ∈ B.unipotentSubgroup F → ‖l (B.leviEmbedding F m * u)‖ ≤ C * X m := by
    induction hl using Submodule.span_induction with
    | mem l hl =>
      obtain ⟨k, rfl⟩ := hl
      let k' : unitaryCompact F N := ⟨Unitary.toUnits k, k.2⟩
      obtain ⟨C, hC⟩ := hmod (leviTensorSlice s k' f)
      refine ⟨C, fun m u hu => ?_⟩
      obtain ⟨p, hp, rfl⟩ := Subgroup.mem_map.mp hu
      have hproj : B.leviProjection F (B.leviInParabolic F m * p) = m := by
        rw [map_mul, B.leviProjection_section F m, (MonoidHom.mem_ker).mp hp, mul_one]
      have h := transportRealization_parabolic hρ f (B.leviInParabolic F m * p) k'
      rw [hproj] at h
      have he : B.leviEmbedding F m * p.val = (B.leviInParabolic F m * p).val := rfl
      change ‖transportRealization s ρ f (B.leviEmbedding F m * p.val * k'.val)‖ ≤ C * X m
      rw [he, h, norm_mul]
      calc ‖inducingCharacter B s m‖ * ‖ρ (leviTensorSlice s k' f) m‖
          ≤ ‖inducingCharacter B s m‖ *
            (C * unitHeight (A := Matrix (Fin N) (Fin N) F) (B.leviEmbedding F m) ^ c₀) :=
            mul_le_mul_of_nonneg_left (hC m) (norm_nonneg _)
        _ = C * X m := by ring
    | zero => exact ⟨0, fun m u _ => by simp⟩
    | add l l' _ _ il il' =>
      obtain ⟨C, hC⟩ := il
      obtain ⟨C', hC'⟩ := il'
      exact ⟨C + C', fun m u hu => (norm_add_le _ _).trans
        ((add_le_add (hC m u hu) (hC' m u hu)).trans_eq (add_mul _ _ _).symm)⟩
    | smul a l _ il =>
      obtain ⟨C, hC⟩ := il
      refine ⟨‖a‖ * C, fun m u hu => ?_⟩
      rw [Pi.smul_apply, smul_eq_mul, norm_mul, mul_assoc]
      exact mul_le_mul_of_nonneg_left (hC m u hu) (norm_nonneg a)
  have hbound (j : Fin d) : ∃ D : ℝ, ∀ k : Matrix.unitaryGroup (Fin N) F, ‖R k (pts j)‖ ≤ D := by
    have hR : Continuous fun k => R k (pts j) :=
      (contMDiff_transportRealization hρ f).continuous.comp
        (continuous_const.mul continuous_unitary_toUnits)
    obtain ⟨D, hD⟩ := (isCompact_univ.image hR.norm).bddAbove
    exact ⟨D, fun k => hD ⟨k, Set.mem_univ _, rfl⟩⟩
  choose D hD using hbound
  choose Cℓ hCℓ using fun j => hspan (ℓ j) (hℓ j)
  refine ⟨∑ j, D j * Cℓ j, fun m u hu k hk => ?_⟩
  let k₀ := compactToUnitary (⟨k, hk⟩ : unitaryCompact F N)
  have hk₀ : (Unitary.toUnits k₀ : Langlands.GeneralLinear N F) = k :=
    toUnits_compactToUnitary ⟨k, hk⟩
  have hR : R k₀ ∈ S := Submodule.subset_span ⟨k₀, rfl⟩
  change ‖H (B.leviEmbedding F m * u * k)‖ ≤ _
  rw [← hk₀]
  change ‖R k₀ (B.leviEmbedding F m * u)‖ ≤ _
  rw [hinterp _ hR, Finset.sum_mul]
  refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
  rw [norm_mul, mul_assoc]
  have h₁ := hD j k₀
  have h₂ := hCℓ j m u hu
  exact mul_le_mul h₁ h₂ (norm_nonneg _) ((norm_nonneg _).trans h₁)

/-- **Integrability of intertwining integrands of moderate transports.** For every exponent `c₀`
there is `c` such that, whenever the real parts of `s` satisfy `Re s_i - Re s_j > c` on the
inversions `(i, j)` of `σ`, the intertwining integrand of the transport of every section through
every Levi realization of moderate growth with exponent `c₀` is integrable at every point. -/
theorem exists_integrable_transportRealization [MeasurableSpace F] [BorelSpace F]
    (μ : AdditiveHaarMeasure F) (σ : Equiv.Perm (Fin B.length)) (c₀ : ℝ) :
    ∃ c : ℝ, ∀ (π : Blocks F B) (s : Fin B.length → ℂ),
      (∀ ij ∈ permutationInversions B.length σ, c < (s ij.1).re - (s ij.2).re) →
      ∀ ρ : LeviCoefficients π →ₗ[ℂ] (B.Levi F → ℂ), IsLeviRealization ρ →
        IsModerateRealization ρ c₀ →
        ∀ (f : inducedKFinite π s) (g : Langlands.GeneralLinear N F),
          Integrable (fun x : InversionCoordinates B σ → F =>
              transportRealization s ρ f
                ((weylRepresentative F B σ)⁻¹ * inversionRadical F B σ x * g))
            (Measure.pi fun _ => μ.measure) := by
  obtain ⟨c, hc⟩ := MajorantIntegrability.intertwiningMajorantIntegrabilityFor μ N B σ c₀
  refine ⟨c, fun π s hs ρ hρ hmod f g => ?_⟩
  obtain ⟨C, hC⟩ := exists_norm_transportRealization_le hρ hmod f
  set C' := max C 1 with hC'
  have hC'pos : 0 < C' := lt_of_lt_of_le one_pos (le_max_right _ _)
  have hcont : Continuous (transportRealization s ρ f) :=
    (contMDiff_transportRealization hρ f).continuous
  have hΦ := hc (fun i => (s i).re) hs (fun h => ‖transportRealization s ρ f h‖ / C')
    (hcont.norm.div_const _) (fun m u hu k hk => by
      rw [abs_of_nonneg (div_nonneg (norm_nonneg _) hC'pos.le), div_le_iff₀ hC'pos,
        ← norm_inducingCharacter]
      refine (hC m u hu k hk).trans ?_
      rw [mul_comm _ C']
      exact mul_le_mul_of_nonneg_right (le_max_left _ _)
        (mul_nonneg (norm_nonneg _) (Real.rpow_nonneg (le_trans zero_le_one
          (le_max_left _ _)) _))) g
  have hmeas : AEStronglyMeasurable (fun x : InversionCoordinates B σ → F =>
      transportRealization s ρ f
        ((weylRepresentative F B σ)⁻¹ * inversionRadical F B σ x * g))
      (Measure.pi fun _ => μ.measure) :=
    (hcont.comp ((continuous_const.mul (continuous_inversionRadical B σ)).mul
      continuous_const)).aestronglyMeasurable
  refine (integrable_norm_iff hmeas).mp ?_
  have := hΦ.const_mul C'
  refine this.congr (Filter.Eventually.of_forall fun x => ?_)
  change C' * (‖_‖ / C') = ‖_‖
  field_simp

end OnePlace

/-! ### Slot integrability of joint realizations -/

section Joint

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {𝕜 : ι → Type} [∀ i, RCLike (𝕜 i)]
  [∀ i, MeasurableSpace (𝕜 i)] [∀ i, BorelSpace (𝕜 i)]
  {N : ℕ} {B : BlockShape N} {W : Type*} [AddCommGroup W] [Module ℂ W]

/-- **Slot integrability from moderate growth.** For every exponent `c₀` there is `c` such that,
whenever the parameters `s i` at every place satisfy `Re s_{i,a} - Re s_{i,b} > c` on the
inversions `(a, b)` of `σ`, every joint realization all of whose slot maps have moderate growth
with exponent `c₀` is slot integrable. -/
theorem exists_isSlotIntegrable (μ : ∀ i, AdditiveHaarMeasure (𝕜 i))
    (σ : Equiv.Perm (Fin B.length)) (c₀ : ℝ) :
    ∃ c : ℝ, ∀ (π : ∀ i, Blocks (𝕜 i) B) (s : ι → Fin B.length → ℂ),
      (∀ i, ∀ ab ∈ permutationInversions B.length σ, c < (s i ab.1).re - (s i ab.2).re) →
      ∀ Θ : JointCoefficients W π →ₗ[ℂ] (JointLevi 𝕜 B → ℂ), IsJointRealization Θ →
        (∀ (b : ι) (c : W) (w : ∀ j, LeviCoefficients (π j)) (m : JointLevi 𝕜 B),
          IsModerateRealization (slotRealization Θ b c w m) c₀) →
        IsSlotIntegrable μ σ s Θ := by
  choose c hc using fun i => exists_integrable_transportRealization (B := B) (μ i) σ c₀
  refine ⟨∑ i, |c i|, fun π s hs Θ hΘ hmod => ?_⟩
  intro b a w m f y
  refine hc b (π b) (s b) (fun ab hab => ?_) _ (hΘ b a w m) (hmod b a w m) f y
  exact lt_of_le_of_lt ((le_abs_self _).trans
    (Finset.single_le_sum (fun i _ => abs_nonneg (c i)) (Finset.mem_univ b))) (hs b ab hab)

end Joint

end Langlands.NormalizedIntertwining.Archimedean
