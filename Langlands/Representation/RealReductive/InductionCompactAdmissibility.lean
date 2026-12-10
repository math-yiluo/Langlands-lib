import Langlands.Representation.RealReductive.InductionRepresentation
import Mathlib.MeasureTheory.Measure.Prod

/-! # Compact admissibility of induction with finite-dimensional coefficients -/

open MeasureTheory
open scoped Matrix

set_option autoImplicit false

namespace Langlands.RealReductive

noncomputable section

private theorem exists_ae_eq_const_of_mul_left
    {K E : Type*} [Group K] [MeasurableSpace K] [MeasurableMul₂ K]
    [TopologicalSpace E] [TopologicalSpace.MetrizableSpace E]
    (μ : Measure K) [IsProbabilityMeasure μ] [μ.IsMulRightInvariant]
    {a : K → E} (hMeas : StronglyMeasurable a)
    (hInv : ∀ g, ∀ᵐ k ∂μ, a (g * k) = a k) :
    ∃ c : E, ∀ᵐ k ∂μ, a k = c := by
  have h : ∀ᵐ k ∂μ, ∀ᵐ g ∂μ, a (g * k) = a k := by
    refine (Measure.ae_ae_comm ?_).mp (Filter.Eventually.of_forall hInv)
    exact (hMeas.comp_measurable (measurable_fst.mul measurable_snd)).measurableSet_eq_fun
      (hMeas.comp_measurable measurable_snd)
  obtain ⟨k, hk⟩ := h.exists
  refine ⟨a k, ?_⟩
  have he := (measurePreserving_mul_right μ k⁻¹).quasiMeasurePreserving.ae hk
  simpa only [mul_assoc, inv_mul_cancel, mul_one] using he

section Representatives

variable {K E : Type*} [MeasurableSpace K] [NormedAddCommGroup E] [NormedSpace ℂ E]
  {μ : Measure K} {d : ℕ}

private def representative (T : (Fin d → ℂ) →ₗ[ℂ] Lp E 2 μ) (k : K) :
    (Fin d → ℂ) →ₗ[ℂ] E :=
  ∑ i : Fin d, (LinearMap.proj i).smulRight (T (Pi.single i 1) k)

private theorem representative_apply (T : (Fin d → ℂ) →ₗ[ℂ] Lp E 2 μ)
    (k : K) (x : Fin d → ℂ) :
    representative T k x = ∑ i : Fin d, x i • T (Pi.single i 1) k := by
  simp [representative]

private theorem ae_eq_representative (T : (Fin d → ℂ) →ₗ[ℂ] Lp E 2 μ)
    (x : Fin d → ℂ) : ∀ᵐ k ∂μ, T x k = representative T k x := by
  classical
  have hx : ∑ i : Fin d, x i • Pi.single i (1 : ℂ) = x := by
    simpa only [Pi.basisFun_repr, Pi.basisFun_apply] using (Pi.basisFun ℂ (Fin d)).sum_repr x
  have heq : T x = ∑ i : Fin d, x i • T (Pi.single i 1) := by
    simp_rw [← map_smul]
    rw [← map_sum, hx]
  filter_upwards [Lp.coeFn_fun_finsetSum Finset.univ (fun i => x i • T (Pi.single i 1)),
    ae_all_iff.2 (fun i => Lp.coeFn_smul (x i) (T (Pi.single i 1)))] with k hsum hsmul
  rw [heq, hsum, representative_apply]
  exact Finset.sum_congr rfl fun i _ => hsmul i

end Representatives

namespace ParabolicPair

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν : P.ComplexDual)

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

local notation "K" => R.maximalCompact
local notation "μ" => R.maximalCompactHaar
local notation "H" => P.normalizedInductionSpace σ ν
local notation "π" => P.normalizedInductionRep σ ν
local notation "L²" => Lp σ.Space 2 μ

private theorem coeFn_normalizedInductionRep_compact (g : K) (f : H) :
    (↑(π g f) : L²) =ᵐ[μ] fun k => (f : L²) (g⁻¹ * k) := by
  let j := (H).subtypeL
  let m := measurePreserving_mul_left μ g⁻¹
  let U := (Lp.compMeasurePreservingₗᵢ (E := σ.Space) (p := 2) ℂ (g⁻¹ * ·) m)
    |>.toContinuousLinearMap
  have h : j.comp (π g) = U.comp j := by
    refine ContinuousLinearMap.ext (congrFun ((P.denseRange_normalizedInductionEmbed σ ν).equalizer
      (j.comp (π g)).continuous (U.comp j).continuous ?_))
    funext F
    change (↑(π g (P.normalizedInductionEmbed σ ν F)) : L²) =
      U (P.normalizedInductionRestrict σ ν F)
    rw [P.normalizedInductionRep_embed, P.coe_normalizedInductionEmbed]
    apply Lp.ext
    filter_upwards [P.coeFn_normalizedInductionRestrict σ ν (P.normalizedInductionTranslation σ ν g F),
      Lp.coeFn_compMeasurePreserving (P.normalizedInductionRestrict σ ν F) m,
      m.quasiMeasurePreserving.ae (P.coeFn_normalizedInductionRestrict σ ν F)] with k h₁ h₂ h₃
    rw [h₁, show U (P.normalizedInductionRestrict σ ν F) k =
      P.normalizedInductionRestrict σ ν F (g⁻¹ * k) from h₂, h₃]
    rfl
  have hf : (↑(π g f) : L²) = U (f : L²) := DFunLike.congr_fun h f
  rw [hf]
  exact Lp.coeFn_compMeasurePreserving (f : L²) m

set_option maxHeartbeats 1200000 in
/-- The normalized induction of a finite-dimensional Hilbert representation is admissible
for the maximal compact subgroup. -/
theorem isAdmissibleLC_normalizedInductionRep [FiniteDimensional ℂ σ.Space] :
    IsAdmissibleLC π K := by
  classical
  intro d τ hτ
  let J := Langlands.Archimedean.intertwiners π K d τ
  change FiniteDimensional ℂ J
  let E (T : J) : (Fin d → ℂ) →ₗ[ℂ] L² := (H).subtype.comp T.1
  let a (T : J) (i : Fin d) (k : K) := representative (E T) k (τ k *ᵥ Pi.single i 1)
  have hτx (x : Fin d → ℂ) : Continuous fun k : K => τ k *ᵥ x := by
    apply continuous_pi
    intro i
    simp only [Matrix.mulVec, dotProduct]
    fun_prop
  have hLeft (T : J) (g : K) : ∀ᵐ k ∂μ, ∀ x : Fin d → ℂ,
      representative (E T) (g * k) (τ g *ᵥ x) = representative (E T) k x := by
    have hBasis (i : Fin d) : ∀ᵐ k ∂μ,
        representative (E T) (g * k) (τ g *ᵥ Pi.single i 1) =
          representative (E T) k (Pi.single i 1) := by
      let x : Fin d → ℂ := Pi.single i 1
      have hT : T.1 (τ g *ᵥ x) = π g (T.1 x) := T.2 g x
      let m := measurePreserving_mul_left μ g
      filter_upwards [m.quasiMeasurePreserving.ae (ae_eq_representative (E T) (τ g *ᵥ x)),
        m.quasiMeasurePreserving.ae (P.coeFn_normalizedInductionRep_compact σ ν g (T.1 x)),
        ae_eq_representative (E T) x] with k h₁ h₂ h₃
      change E T (τ g *ᵥ x) (g * k) = _ at h₁
      change (↑(π g (T.1 x)) : L²) (g * k) = E T x (g⁻¹ * (g * k)) at h₂
      rwa [← h₁, show E T (τ g *ᵥ x) = ↑(π g (T.1 x)) from
        congrArg Subtype.val hT, h₂, inv_mul_cancel_left]
    filter_upwards [ae_all_iff.2 hBasis] with k hk x
    have h : (representative (E T) (g * k)).comp (τ g).mulVecLin =
        representative (E T) k := by
      apply (Pi.basisFun ℂ (Fin d)).ext
      simpa only [LinearMap.comp_apply, Matrix.mulVecLin_apply, Pi.basisFun_apply] using hk
    exact DFunLike.congr_fun h x
  have hc (T : J) (i : Fin d) : ∃ c : σ.Space, ∀ᵐ k ∂μ, a T i k = c := by
    have hm : StronglyMeasurable (a T i) := by
      simp only [a, representative_apply]
      apply Finset.stronglyMeasurable_fun_sum
      intro j _
      exact ((continuous_apply j).comp (hτx (Pi.single i 1))).stronglyMeasurable.smul
        (Lp.stronglyMeasurable (E T (Pi.single j 1)))
    apply exists_ae_eq_const_of_mul_left μ hm
    intro g
    filter_upwards [hLeft T g] with k hk
    simpa only [a, map_mul, Matrix.mulVec_mulVec] using hk (τ k *ᵥ Pi.single i 1)
  choose c hc using hc
  let C : J →ₗ[ℂ] (Fin d → σ.Space) :=
    { toFun := c
      map_add' := by
        intro T S
        funext i
        have hAdd (j : Fin d) : ∀ᵐ k ∂μ, E (T + S) (Pi.single j 1) k =
            E T (Pi.single j 1) k + E S (Pi.single j 1) k :=
          Lp.coeFn_add (E T (Pi.single j 1)) (E S (Pi.single j 1))
        obtain ⟨k, hTS, hT, hS, h⟩ :=
          ((hc (T + S) i).and ((hc T i).and ((hc S i).and (ae_all_iff.2 hAdd)))).exists
        change c (T + S) i = c T i + c S i
        simp only [← hTS, ← hT, ← hS, a, representative_apply, h, smul_add, Finset.sum_add_distrib]
      map_smul' := by
        intro s T
        funext i
        have hSmul (j : Fin d) : ∀ᵐ k ∂μ, E (s • T) (Pi.single j 1) k =
            s • E T (Pi.single j 1) k :=
          Lp.coeFn_smul s (E T (Pi.single j 1))
        obtain ⟨k, hsT, hT, h⟩ := ((hc (s • T) i).and ((hc T i).and
          (ae_all_iff.2 hSmul))).exists
        change c (s • T) i = s • c T i
        simp only [← hsT, ← hT, a, representative_apply, Finset.smul_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [h j, smul_comm s] }
  refine FiniteDimensional.of_injective C ?_
  intro T S h
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  apply Subtype.ext
  apply Lp.ext
  change ∀ᵐ k ∂μ, E T x k = E S x k
  filter_upwards [ae_eq_representative (E T) x, ae_eq_representative (E S) x,
    ae_all_iff.2 (hc T), ae_all_iff.2 (hc S)] with k hT hS hcT hcS
  have hTwist : (representative (E T) k).comp (τ k).mulVecLin =
      (representative (E S) k).comp (τ k).mulVecLin := by
    apply (Pi.basisFun ℂ (Fin d)).ext
    intro i
    simp only [Pi.basisFun_apply, LinearMap.comp_apply, Matrix.mulVecLin_apply]
    change a T i k = a S i k
    exact (hcT i).trans ((congrFun h i).trans (hcS i).symm)
  have hx : τ k *ᵥ (τ k⁻¹ *ᵥ x) = x := by
    rw [Matrix.mulVec_mulVec, ← map_mul, mul_inv_cancel, map_one, Matrix.one_mulVec]
  rw [hT, hS, ← hx]
  exact DFunLike.congr_fun hTwist (τ k⁻¹ *ᵥ x)

end ParabolicPair

end

end Langlands.RealReductive
