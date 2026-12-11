import Langlands.Representation.RealReductive.InducedRepresentation
import Langlands.Representation.RealReductive.LanglandsClassification.ParabolicOpenChamber
import Langlands.Representation.RealReductive.ParabolicRootTrace

/-! # Normalized induction for equal split parts and nilradicals -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open MeasureTheory

universe u v w

attribute [local instance] RealReductiveGroup.maximalCompactMeasurableSpace
  RealReductiveGroup.maximalCompactBorelSpace

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}

/-- Read the same linear form on the equal split component. -/
def sameSplitParameter {P Q : ParabolicPair R} (h : P.splitPart = Q.splitPart)
    (ν : P.ComplexDual) : Q.ComplexDual :=
  (show P.splitPart →ₗ[ℝ] ℂ from ν).comp (LinearEquiv.ofEq _ _ h.symm).toLinearMap

/-- Read the coefficient action on the equal zero Levi subgroup. -/
abbrev sameLeviCoefficient {P Q : ParabolicPair R} (h : P.splitPart = Q.splitPart)
    (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) :
    HilbertRepresentation.{v, w} Q.zeroLeviSubgroup where
  Space := σ.Space
  action := σ.action.comp (Subgroup.inclusion (zeroLeviSubgroup_eq_of_splitPart_eq h).symm.le)
  continuous_action := σ.continuous_action.comp
    (((continuous_inclusion (zeroLeviSubgroup_eq_of_splitPart_eq h).symm.le).comp
      continuous_fst).prodMk continuous_snd)

variable {P Q : ParabolicPair R} (hs : P.splitPart = Q.splitPart)
  (hn : P.nilradical = Q.nilradical)
  (σ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν : P.ComplexDual)

include hn in
private theorem rho_of_same_nilradical (X : Q.splitPart) :
    P.rho (LinearEquiv.ofEq _ _ hs.symm X) = Q.rho X := by
  let e := LinearEquiv.ofEq _ _ hn
  let X₀ := LinearEquiv.ofEq _ _ hs.symm X
  have h : e.conj (P.nilradicalSplitAd X₀) = Q.nilradicalSplitAd X := by
    apply LinearMap.ext
    intro Y
    apply Subtype.ext
    rw [LinearEquiv.conj_apply_apply]
    change (P.nilradicalSplitAd X₀ (e.symm Y) : A) = (Q.nilradicalSplitAd X Y : A)
    rw [P.coe_nilradicalSplitAd, Q.coe_nilradicalSplitAd]
    rfl
  have htrace := LinearMap.trace_conj' (P.nilradicalSplitAd X₀) e
  rw [h, P.trace_nilradicalAd, Q.trace_nilradicalAd] at htrace
  exact (mul_left_cancel₀ (by norm_num : (2 : ℝ) ≠ 0) htrace).symm

private theorem mem_normalizedInductionSmooth_iff_man {F : G → σ.Space} :
    F ∈ P.normalizedInductionSmooth σ ν ↔
      IsSmoothAlong (R.coverOneParameter (MonoidHom.id G)) F ∧
      ∀ (g : G) (m : P.zeroLeviSubgroup) (X : P.splitPart) (n : P.nilradicalSubgroup),
        F (g * (m : G) * R.exp ⟨X, P.splitPart_le X.2⟩ * n) =
          Complex.exp (-(ν X + (P.rho X : ℂ))) • σ.action m⁻¹ (F g) := by
  constructor
  · intro h
    refine ⟨h.1, fun g m X n => ?_⟩
    have hc := h.2 g ⟨m, m.2⟩ X ⟨n, P.coverN_id.ge n.2⟩
    rw [P.coverA_id] at hc
    exact hc
  · rintro ⟨hsmooth, h⟩
    refine ⟨hsmooth, fun g m X n => ?_⟩
    rw [P.coverA_id]
    exact h g ⟨m, m.2⟩ X ⟨n, P.coverN_id.le n.2⟩

local notation "σ₁" => sameLeviCoefficient hs σ
local notation "ν₁" => sameSplitParameter hs ν

include hn in
private theorem normalizedInductionSmooth_of_sameParabolic :
    P.normalizedInductionSmooth σ ν = Q.normalizedInductionSmooth σ₁ ν₁ := by
  have hm := zeroLeviSubgroup_eq_of_splitPart_eq hs
  have hN : P.nilradicalSubgroup = Q.nilradicalSubgroup := by
    unfold nilradicalSubgroup
    rw [hn]
  let e := LinearEquiv.ofEq _ _ hs
  ext F
  rw [mem_normalizedInductionSmooth_iff_man σ ν, mem_normalizedInductionSmooth_iff_man σ₁ ν₁]
  apply and_congr_right
  intro _
  constructor
  · intro h g m X n
    have hr := h g ⟨m, hm.ge m.2⟩ (e.symm X) ⟨n, hN.ge n.2⟩
    have hρ : P.rho (e.symm X) = Q.rho X := rho_of_same_nilradical hs hn X
    rw [hρ] at hr
    exact hr
  · intro h g m X n
    have hr := h g ⟨m, hm.le m.2⟩ (e X) ⟨n, hN.le n.2⟩
    rw [← rho_of_same_nilradical hs hn (e X)] at hr
    change _ = Complex.exp (-(ν (e.symm (e X)) + (P.rho (e.symm (e X)) : ℂ))) • _ at hr
    rw [e.symm_apply_apply] at hr
    exact hr

private theorem normalizedInductionRestrict_of_eq
    (F : P.normalizedInductionSmooth σ ν) (F₁ : Q.normalizedInductionSmooth σ₁ ν₁)
    (h : (F : G → σ.Space) = (F₁ : G → σ.Space)) :
    P.normalizedInductionRestrict σ ν F = Q.normalizedInductionRestrict σ₁ ν₁ F₁ := by
  apply Lp.ext
  filter_upwards [P.coeFn_normalizedInductionRestrict σ ν F,
    Q.coeFn_normalizedInductionRestrict σ₁ ν₁ F₁] with k hk hk₁
  exact hk.trans ((congrFun h (k : G)).trans hk₁.symm)

include hn in
private theorem normalizedInductionSpace_of_sameParabolic :
    P.normalizedInductionSpace σ ν = Q.normalizedInductionSpace σ₁ ν₁ := by
  unfold normalizedInductionSpace
  congr 1
  have hsmooth := normalizedInductionSmooth_of_sameParabolic hs hn σ ν
  ext f
  constructor
  · rintro ⟨F, rfl⟩
    let F₁ : Q.normalizedInductionSmooth σ₁ ν₁ := ⟨F, hsmooth.le F.2⟩
    exact ⟨F₁, (normalizedInductionRestrict_of_eq hs σ ν F F₁ rfl).symm⟩
  · rintro ⟨F₁, rfl⟩
    let F : P.normalizedInductionSmooth σ ν := ⟨F₁, hsmooth.ge F₁.2⟩
    exact ⟨F, normalizedInductionRestrict_of_eq hs σ ν F F₁ rfl⟩

include hn in
/-- The identity on compact-picture functions is an isometry between the
inductions from two pairs with equal split components and nilradicals. -/
def normalizedInductionCongr :
    (P.normalizedInduction σ ν).Space ≃ₗᵢ[ℂ] (Q.normalizedInduction σ₁ ν₁).Space :=
  LinearIsometryEquiv.ofEq _ _ (normalizedInductionSpace_of_sameParabolic hs hn σ ν)

/-- The compact-picture isometry intertwines the full group actions. -/
theorem normalizedInductionCongr_intertwines (g : G) (x : (P.normalizedInduction σ ν).Space) :
    normalizedInductionCongr hs hn σ ν ((P.normalizedInduction σ ν).action g x) =
      (Q.normalizedInduction σ₁ ν₁).action g (normalizedInductionCongr hs hn σ ν x) := by
  let e := normalizedInductionCongr hs hn σ ν
  refine congrFun ((P.denseRange_normalizedInductionEmbed σ ν).equalizer
    (e.continuous.comp ((P.normalizedInduction σ ν).action g).continuous)
    (((Q.normalizedInduction σ₁ ν₁).action g).continuous.comp e.continuous) ?_) x
  funext F
  let F₁ : Q.normalizedInductionSmooth σ₁ ν₁ :=
    ⟨F, (normalizedInductionSmooth_of_sameParabolic hs hn σ ν).le F.2⟩
  have he (H : P.normalizedInductionSmooth σ ν) (H₁ : Q.normalizedInductionSmooth σ₁ ν₁)
      (h : (H : G → σ.Space) = (H₁ : G → σ.Space)) :
      e (P.normalizedInductionEmbed σ ν H) = Q.normalizedInductionEmbed σ₁ ν₁ H₁ := by
    apply Subtype.ext
    exact normalizedInductionRestrict_of_eq hs σ ν H H₁ h
  change e ((P.normalizedInduction σ ν).action g (P.normalizedInductionEmbed σ ν F)) =
    (Q.normalizedInduction σ₁ ν₁).action g (e (P.normalizedInductionEmbed σ ν F))
  rw [he F F₁ rfl, P.normalizedInduction_action_embed, Q.normalizedInduction_action_embed]
  exact he _ _ rfl

end Langlands.RealReductive.ParabolicPair
