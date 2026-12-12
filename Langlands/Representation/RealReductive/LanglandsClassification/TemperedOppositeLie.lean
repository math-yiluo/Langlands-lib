import Langlands.Representation.RealReductive.HarishChandraSpaceDense
import Langlands.Representation.RealReductive.ExponentialOneParameterLaw
import Langlands.Representation.RealReductive.LanglandsClassification.TemperedOppositeVector

/-!
# Equivariance of the opposite intertwiner

The map `x ↦ oppositeVector x` restricts to a linear map `oppositeMap` between the
Harish-Chandra modules of the normalized inductions from `P` and from the opposite parabolic
pair. It commutes with `K`, and, by differentiation under the integral sign in the scalar
formula `⟪z, F'(g)⟫ = ∫ ⟪z, F(g n̄)⟫ dn̄`, with the action of the complexified Lie algebra.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.TemperedOpposite

open MeasureTheory Langlands.Analysis
open scoped InnerProductSpace

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

theorem exp_zero_smul (X : R.lieAlgebra) : R.exp ((0 : ℝ) • X) = 1 := by
  have h := R.exp_add_smul X 0 0
  rw [add_zero] at h
  exact mul_left_cancel (h.symm.trans (mul_one _).symm)

/-- A derivative of `s ↦ Φ(exp(s X)⁻¹ h)` at `0` for every `h` gives one at every `t`. -/
theorem hasDerivAt_exp_inv_mul {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    (X : R.lieAlgebra) {Φ Φ₁ : G → E}
    (hΦ : ∀ h : G, HasDerivAt (fun s : ℝ => Φ ((R.exp (s • X))⁻¹ * h)) (Φ₁ h) 0)
    (t : ℝ) (h : G) :
    HasDerivAt (fun s : ℝ => Φ ((R.exp (s • X))⁻¹ * h)) (Φ₁ ((R.exp (t • X))⁻¹ * h)) t := by
  have h0 := hΦ ((R.exp (t • X))⁻¹ * h)
  have h1 : HasDerivAt (fun s : ℝ => Φ ((R.exp ((s - t) • X))⁻¹ * ((R.exp (t • X))⁻¹ * h)))
      (Φ₁ ((R.exp (t • X))⁻¹ * h)) t :=
    HasDerivAt.comp_sub_const t t (by rwa [sub_self])
  refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun s => ?_)
  dsimp only
  have e : t + (s - t) = s := by ring
  rw [← mul_assoc, ← mul_inv_rev, ← R.exp_add_smul, e]

variable {P : ParabolicPair R} {σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup}
  {ν : P.ComplexDual}

/-- Inner products against the dense subspace `leviHC` separate vectors. -/
theorem eq_of_forall_inner_leviHC {u u' : σ.Space}
    (h : ∀ w ∈ leviHC P σ, ⟪w, u⟫_ℂ = ⟪w, u'⟫_ℂ) : u = u' := by
  have hd : Dense ((leviHC P σ : Submodule ℂ σ.Space) : Set σ.Space) :=
    dense_harishChandraSpace P.zeroLevi σ.toFrechet
  have hc : IsClosed {w : σ.Space | ⟪w, u - u'⟫_ℂ = 0} :=
    isClosed_eq (continuous_id.inner continuous_const) continuous_const
  have hsub : closure (leviHC P σ : Set σ.Space) ⊆ {w : σ.Space | ⟪w, u - u'⟫_ℂ = 0} :=
    hc.closure_subset_iff.2 fun w hw => by
      simp only [Set.mem_ofPred_eq, inner_sub_right, h w hw, sub_self]
  have hmem : u - u' ∈ closure (leviHC P σ : Set σ.Space) := by
    rw [hd.closure_eq]
    exact Set.mem_univ _
  have h0 : ⟪u - u', u - u'⟫_ℂ = 0 := hsub hmem
  rwa [inner_self_eq_zero, sub_eq_zero] at h0

variable (represent : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet →ₗ[ℂ]
    P.normalizedInductionSmooth σ ν)
  [MeasurableSpace (P.coverNbar (MonoidHom.id G))]
  (μ : Measure (P.coverNbar (MonoidHom.id G)))
  [BorelSpace (P.coverNbar (MonoidHom.id G))] [μ.IsHaarMeasure]

section Hyp

variable (hA : OppositeRadicalConjugationStatement R) (hR : R.IsInnerType)
  (hσ : IsIrreducibleTemperedInducingRepresentation P σ)
  (hB : OppositeRadicalXiMajorantStatement R)
  (hν : ∀ α ∈ P.positiveRoots, ∀ H : P.splitPart, P.IsTraceDual α H → 0 < realPart P ν H)
  (hK : ∀ (k : R.maximalCompact) (a : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet),
      represent (harishChandraKAction R _ k a) =
        P.normalizedInductionTranslation σ ν (k : G) (represent a))

include hR hσ hB hν hK in
/-- **Differentiation under the integral sign**: the derivative at `0` of
`t ↦ ∫ ⟪z, F_x(exp(t X)⁻¹ g n̄)⟫ dn̄` is `∫ ⟪z, F_{dπ(X) x}(g n̄)⟫ dn̄`. -/
theorem hasDerivAt_integral_exp
    (hD : ∀ (X : R.lieAlgebra) (a : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet)
      (g : G), HasDerivAt (fun t : ℝ => (represent a).1 ((R.exp (t • X))⁻¹ * g))
        ((represent (harishChandraLieOperator R _ X a)).1 g) 0)
    (X : R.lieAlgebra) (x : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet) (g : G)
    {z : σ.Space} (hz : z ∈ leviFinite P σ) :
    HasDerivAt (fun t : ℝ => ∫ n, ⟪z, (represent x).1 ((R.exp (t • X))⁻¹ * g * (n : G))⟫_ℂ ∂μ)
      (∫ n, ⟪z, (represent (harishChandraLieOperator R _ X x)).1 (g * (n : G))⟫_ℂ ∂μ) 0 := by
  set x₁ := harishChandraLieOperator R _ X x
  have hcont : Continuous fun t : ℝ => (R.exp (t • X))⁻¹ * g :=
    (R.continuous_exp.comp (continuous_id.smul continuous_const)).inv.mul continuous_const
  obtain ⟨b, hb, hle⟩ := exists_integrable_bound represent hR hσ hB hν hK
    (mem_orbitSpan_self x₁) hz μ ((isCompact_Icc (a := (-1 : ℝ)) (b := 1)).image hcont)
  have hderiv : ∀ (n : P.coverNbar (MonoidHom.id G)) (t : ℝ), HasDerivAt
      (fun s : ℝ => ⟪z, (represent x).1 ((R.exp (s • X))⁻¹ * g * (n : G))⟫_ℂ)
      ⟪z, (represent x₁).1 ((R.exp (t • X))⁻¹ * g * (n : G))⟫_ℂ t := by
    intro n t
    have h1 := hasDerivAt_exp_inv_mul X (hD X x) t (g * (n : G))
    have h2 := (((innerSL ℂ z).restrictScalars ℝ).hasFDerivAt).comp_hasDerivAt t h1
    simp only [mul_assoc]
    exact h2
  have key := hasDerivAt_integral_of_dominated_loc_of_deriv_le (μ := μ) (x₀ := (0 : ℝ))
    (F := fun (t : ℝ) (n : P.coverNbar (MonoidHom.id G)) =>
      ⟪z, (represent x).1 ((R.exp (t • X))⁻¹ * g * (n : G))⟫_ℂ)
    (F' := fun (t : ℝ) (n : P.coverNbar (MonoidHom.id G)) =>
      ⟪z, (represent x₁).1 ((R.exp (t • X))⁻¹ * g * (n : G))⟫_ℂ)
    (s := Set.Ioo (-1 : ℝ) 1) (bound := b) (Ioo_mem_nhds (by norm_num) (by norm_num))
    (Filter.Eventually.of_forall fun t =>
      (continuous_inner_apply_mul (represent x).2 z _).aestronglyMeasurable)
    (integrable_inner_apply_mul represent hR hσ hB hν hK (mem_orbitSpan_self x) hz μ _)
    (continuous_inner_apply_mul (represent x₁).2 z _).aestronglyMeasurable
    (Filter.Eventually.of_forall fun n t ht => hle _ ⟨t, ⟨ht.1.le, ht.2.le⟩, rfl⟩ n)
    hb
    (Filter.Eventually.of_forall fun n t _ => hderiv n t)
  have h := key.2
  simp only [exp_zero_smul, inv_one, one_mul] at h
  exact h

include hA hR hσ hB hν hK

/-- The opposite intertwiner on Harish-Chandra modules. -/
def oppositeMap :
    harishChandraSpace R (P.normalizedInduction σ ν).toFrechet →ₗ[ℂ]
      harishChandraSpace R (P.opposite.normalizedInduction σ ν).toFrechet :=
  LinearMap.codRestrict _ (oppositeVectorLinear represent μ hA hR hσ hB hν hK)
    (oppositeVector_mem_harishChandraSpace represent μ hA hR hσ hB hν hK)

theorem coe_oppositeMap
    (x : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet) :
    (oppositeMap represent μ hA hR hσ hB hν hK x :
        (P.opposite.normalizedInduction σ ν).toFrechet.Space) =
      oppositeVector represent μ x :=
  rfl

/-- `K`-equivariance of the opposite intertwiner. -/
theorem oppositeMap_kAction (k : R.maximalCompact)
    (x : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet) :
    oppositeMap represent μ hA hR hσ hB hν hK (harishChandraKAction R _ k x) =
      harishChandraKAction R _ k (oppositeMap represent μ hA hR hσ hB hν hK x) := by
  apply Subtype.ext
  exact (action_oppositeVector represent μ hA hR hσ hB hν hK k x).symm

variable (represent' : harishChandraSpace R (P.opposite.normalizedInduction σ ν).toFrechet →ₗ[ℂ]
    P.opposite.normalizedInductionSmooth σ ν)
  (hE' : ∀ a : harishChandraSpace R (P.opposite.normalizedInduction σ ν).toFrechet,
    P.opposite.normalizedInductionEmbed σ ν (represent' a) =
      (a : (P.opposite.normalizedInduction σ ν).toFrechet.Space))
include hE'

/-- The smooth representative of `oppositeMap x` restricts to `f_x` on `K`. -/
theorem represent_oppositeMap_apply
    (x : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet) (k : R.maximalCompact) :
    (represent' (oppositeMap represent μ hA hR hσ hB hν hK x)).1 k =
      oppositeValue represent μ x k :=
  apply_compact_of_embed_eq represent μ hA hR hσ hB hν hK x (hE' _) k

/-- **The scalar formula** for the smooth representative of `oppositeMap x`. -/
theorem inner_represent_oppositeMap
    (x : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet) (g : G) {z : σ.Space}
    (hz : z ∈ leviFinite P σ) :
    ⟪z, (represent' (oppositeMap represent μ hA hR hσ hB hν hK x)).1 g⟫_ℂ =
      ∫ n, ⟪z, (represent x).1 (g * (n : G))⟫_ℂ ∂μ :=
  inner_eq_integral represent μ hA hR hσ hB hν hK (represent' _).2 x
    (represent_oppositeMap_apply represent μ hA hR hσ hB hν hK represent' hE' x) g hz

/-- Equivariance for the real Lie algebra. -/
theorem oppositeMap_lieOperator
    (hD : ∀ (X : R.lieAlgebra) (a : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet)
      (g : G), HasDerivAt (fun t : ℝ => (represent a).1 ((R.exp (t • X))⁻¹ * g))
        ((represent (harishChandraLieOperator R _ X a)).1 g) 0)
    (hD' : ∀ (X : R.lieAlgebra)
      (a : harishChandraSpace R (P.opposite.normalizedInduction σ ν).toFrechet) (g : G),
        HasDerivAt (fun t : ℝ => (represent' a).1 ((R.exp (t • X))⁻¹ * g))
          ((represent' (harishChandraLieOperator R _ X a)).1 g) 0)
    (X : R.lieAlgebra) (x : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet) :
    oppositeMap represent μ hA hR hσ hB hν hK (harishChandraLieOperator R _ X x) =
      harishChandraLieOperator R _ X (oppositeMap represent μ hA hR hσ hB hν hK x) := by
  set j := oppositeMap represent μ hA hR hσ hB hν hK
  have hfun : (represent' (j (harishChandraLieOperator R _ X x))).1 =
      (represent' (harishChandraLieOperator R _ X (j x))).1 := by
    funext g
    apply eq_of_forall_inner_leviHC
    intro w hw
    have hz := mem_leviFinite_of_mem hw
    rw [inner_represent_oppositeMap represent μ hA hR hσ hB hν hK represent' hE' _ g hz]
    have h1 := hasDerivAt_integral_exp represent μ hR hσ hB hν hK hD X x g hz
    have h2 : HasDerivAt
        (fun t : ℝ => ⟪w, (represent' (j x)).1 ((R.exp (t • X))⁻¹ * g)⟫_ℂ)
        ⟪w, (represent' (harishChandraLieOperator R _ X (j x))).1 g⟫_ℂ 0 :=
      (((innerSL ℂ w).restrictScalars ℝ).hasFDerivAt).comp_hasDerivAt 0 (hD' X (j x) g)
    have heq : (fun t : ℝ => ⟪w, (represent' (j x)).1 ((R.exp (t • X))⁻¹ * g)⟫_ℂ) =
        fun t : ℝ => ∫ n, ⟪w, (represent x).1 ((R.exp (t • X))⁻¹ * g * (n : G))⟫_ℂ ∂μ := by
      funext t
      exact inner_represent_oppositeMap represent μ hA hR hσ hB hν hK represent' hE' x _ hz
    rw [heq] at h2
    exact (h2.unique h1).symm
  apply Subtype.ext
  have h := congrArg (P.opposite.normalizedInductionEmbed σ ν)
    (Subtype.ext hfun : represent' (j (harishChandraLieOperator R _ X x)) =
      represent' (harishChandraLieOperator R _ X (j x)))
  rw [hE', hE'] at h
  exact h

/-- Equivariance for the complexified Lie algebra. -/
theorem oppositeMap_lieAction
    (hD : ∀ (X : R.lieAlgebra) (a : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet)
      (g : G), HasDerivAt (fun t : ℝ => (represent a).1 ((R.exp (t • X))⁻¹ * g))
        ((represent (harishChandraLieOperator R _ X a)).1 g) 0)
    (hD' : ∀ (X : R.lieAlgebra)
      (a : harishChandraSpace R (P.opposite.normalizedInduction σ ν).toFrechet) (g : G),
        HasDerivAt (fun t : ℝ => (represent' a).1 ((R.exp (t • X))⁻¹ * g))
          ((represent' (harishChandraLieOperator R _ X a)).1 g) 0)
    (Z : R.complexLieAlgebra) (x : harishChandraSpace R (P.normalizedInduction σ ν).toFrechet) :
    oppositeMap represent μ hA hR hσ hB hν hK (harishChandraLieAction R _ Z x) =
      harishChandraLieAction R _ Z (oppositeMap represent μ hA hR hσ hB hν hK x) := by
  induction Z using TensorProduct.inductionOn with
  | tmul c X =>
    rw [harishChandraLieAction_tmul, harishChandraLieAction_tmul, LinearMap.smul_apply,
      LinearMap.smul_apply, map_smul,
      oppositeMap_lieOperator represent μ hA hR hσ hB hν hK represent' hE' hD hD' X x]
  | add Z₁ Z₂ h₁ h₂ =>
    rw [map_add, map_add, LinearMap.add_apply, LinearMap.add_apply, map_add, h₁, h₂]

end Hyp

end Langlands.RealReductive.TemperedOpposite
