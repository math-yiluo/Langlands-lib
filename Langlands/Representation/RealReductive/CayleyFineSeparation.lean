import Langlands.Representation.RealReductive.VoganPhaseDifferential
import Langlands.Representation.RealReductive.VoganBottomSpectrum

/-! # Distinguishing fine compact labels by singular rotations -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Langlands.RealReductive
open Module
open private VoganCompactType.differential_eigen_of_pow from
  Langlands.Representation.RealReductive.VoganBottomSpectrum
open private VoganCharacterData.IsFineCompactLabel.even_matched from
  Langlands.Representation.RealReductive.VoganMatchedLines
universe u v w w'
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}

namespace VoganCompactType
variable {P : ParabolicPair R} {μ : VoganCompactType.{u,v,w} R} {τ : VoganCompactType.{u,v,w'} R}
  (f : μ.module.Space →ₗ[ℂ] τ.module.Space)
local notation "ρ" => μ.module.groupAction
local notation "σ" => τ.module.groupAction

private theorem map_compact_curve (hd : ∀ Y x, f (μ.compactDifferential Y x) = τ.compactDifferential Y (f x))
    (Y : R.realKAlgebra) (t : ℝ) (x : μ.module.Space) :
    f (ρ (R.maximalCompactOneParameter Y.property t) x) =
      σ (R.maximalCompactOneParameter Y.property t) (f x) := by
  let := μ.finite
  let k := R.maximalCompactOneParameter Y.property t
  let U := LinearMap.ker (f.comp (ρ k) - (σ k).comp f)
  suffices (⊤ : Submodule ℂ μ.module.Space) ≤ U by
    exact sub_eq_zero.mp (this (show x ∈ (⊤ : Submodule ℂ μ.module.Space) from trivial))
  rw [← Module.End.iSup_maxGenEigenspace_eq_top (μ.compactDifferential Y)]
  refine iSup_le fun c v hv => ?_
  obtain ⟨n,hn⟩ := (Module.End.mem_maxGenEigenspace _ _ _).mp hv
  have he := VoganCompactType.differential_eigen_of_pow μ Y c n v hn
  have he' : (τ.compactDifferential Y - c • 1) (f v) = 0 := by
    simpa only [LinearMap.sub_apply,LinearMap.smul_apply,Module.End.one_apply,map_sub,map_smul,map_zero,hd]
      using congrArg f he
  change f (ρ (R.maximalCompactOneParameter Y.property t) v) -
    σ (R.maximalCompactOneParameter Y.property t) (f v) = 0
  rw [μ.action_of_eigen Y v c he t,τ.action_of_eigen Y (f v) c he' t,map_smul,sub_self]

/-- Compact intertwining follows from the differential and the normalizer,
including for disconnected maximal compact subgroups. -/
theorem group_intertwines_of_normalizer (hp : P.IsMinimal)
    (hn : ∀ k : P.compactWeylNormalizer, ∀ x, f (ρ k x) = σ k (f x))
    (hd : ∀ Y x, f (μ.compactDifferential Y x) = τ.compactDifferential Y (f x))
    (k : R.maximalCompact) (x : μ.module.Space) : f (ρ k x) = σ k (f x) := by
  let S : Set R.maximalCompact := {j | ∀ v, f (ρ (j * k) v) = σ (j * k) (f v)}
  have hs : IsClosed S := by
    have he : S = {j | ∀ v, ∀ l : Module.Dual ℂ τ.module.Space,
        l (f (ρ (j * k) v)) = l (σ (j * k) (f v))} := by
      ext j
      change (∀ v, _ = _) ↔ ∀ v, ∀ l : Module.Dual ℂ τ.module.Space, _ = _
      apply forall_congr'
      intro v
      rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
      simp only [map_sub, sub_eq_zero]
    rw [he]
    simp only [Set.ofPred_forall]
    refine isClosed_iInter fun v => isClosed_iInter fun l => isClosed_eq ?_ ?_
    · exact (μ.module.isGKModule.2.1 v (l.comp f)).comp (continuous_id.mul continuous_const)
    · exact (τ.module.isGKModule.2.1 (f v) l).comp (continuous_id.mul continuous_const)
  have hne : S.Nonempty := ⟨k⁻¹,by intro v; rw [inv_mul_cancel,map_one,map_one]; rfl⟩
  have hm (j) (hj : j ∈ S) (Y : R.realKAlgebra) (t : ℝ) :
      R.maximalCompactOneParameter Y.property t * j ∈ S := by
    intro v
    rw [mul_assoc,map_mul (ρ),map_mul (σ),Module.End.mul_apply,Module.End.mul_apply,
      map_compact_curve f hd,hj v]
  obtain ⟨j,hj,hN⟩ := P.exists_mem_compactWeylNormalizer hp S hs.isCompact hne hm
  have h := hn (⟨j,hN⟩ : P.compactWeylNormalizer)⁻¹ (ρ (j * k) x)
  change f (ρ j⁻¹ (ρ (j * k) x)) = σ j⁻¹ (f (ρ (j * k) x)) at h
  rwa [hj x,← Module.End.mul_apply,← Module.End.mul_apply,← map_mul,← map_mul,inv_mul_cancel_left] at h
end VoganCompactType

namespace ParabolicPair
variable (P : ParabolicPair R)

/-- The zero direction is the phase for comparing untwisted actions. -/
def zeroDirection : P.IntegralDirection := ⟨0,fun {_} _ => ⟨0,by simp⟩⟩

theorem normalizerTwist_zeroDirection (hR : R.IsInnerType) (hp : P.IsMinimal)
    (k : P.compactWeylNormalizer) : P.zeroDirection.normalizerTwist hR hp k = k := by
  have he := P.zeroDirection.normalizerTwist_spec hR hp k
  rw [show Multiplicative.ofAdd P.zeroDirection.point = 1 from rfl,map_one,
      SemiconjBy,one_mul,mul_one] at he
  exact P.normalizerUnit_injective he.symm

theorem compactLieTwist_zeroDirection (hp : P.IsMinimal) (X : R.kAlgebra) :
    P.zeroDirection.compactLieTwist hp X = X := by
  apply Subtype.ext
  rw [IntegralDirection.compactLieTwist_val,IntegralDirection.lieTwist,
    show P.zeroDirection.point = 0 from rfl,map_zero,TensorProduct.tmul_zero,R.complexExpAdjoint_apply]
  simp [expAd]

/-- Products of the chosen singular rotations stabilizing the inducing character. -/
def singularStabilizer (hp : P.IsMinimal) (δ : P.zeroLeviSubgroup →* ℂˣ) :
    Subgroup P.compactWeylNormalizer := P.singularRotations hp δ ⊓ P.characterStabilizer δ
end ParabolicPair

namespace VoganCharacterData.IsFineCompactLabel
variable {γ : VoganCharacterData R} {Q : VoganThetaParabolic R}
  {P : ParabolicPair Q.levi.group} {δ : P.zeroLeviSubgroup →* ℂˣ} {ν : P.ComplexDual}
  {μ : VoganCompactType.{u,v,w} Q.levi.group} (h : γ.IsFineCompactLabel Q P δ ν μ)
  {μ' : VoganCompactType.{u,v,w'} Q.levi.group} (h' : γ.IsFineCompactLabel Q P δ ν μ')
local notation "N" => P.compactWeylNormalizer
local notation "ρ" => μ.module.groupAction
local notation "σ" => μ'.module.groupAction
set_option quotPrecheck false in
local notation "hp" => h.1.1.isMinimal
set_option quotPrecheck false in
local notation "hL" => Q.levi_isInnerType (connectedRealPointsInnerType A G R γ.connectedRealPoints)

include h' in
/-- If all stabilizing singular rotations have matching scalars on two
inducing lines, the full compact labels are equivalent. -/
theorem equivalent_of_singular_scalars
    (x : P.inducingCharacterSpace hp δ μ) (y : P.inducingCharacterSpace hp δ μ')
    (hx : x ≠ 0) (hy : y ≠ 0)
    (hs : ∀ k ∈ P.singularRotations hp δ ⊓ P.characterStabilizer δ,
      ∃ c : ℂ, c ≠ 0 ∧ ρ k x.val = c • x.val ∧ σ k y.val = c • y.val) :
    μ.module.IsEquivalent μ'.module := by
  have hm : P.characterStabilizer δ ≤ h.matchedSubgroup (μ' := μ') P.zeroDirection x.val y.val := by
    refine h.stabilizer_le_of_singular _ ?_ (VoganCharacterData.IsFineCompactLabel.even_matched h h' _ x y hx) ?_
    · intro m
      refine ⟨δ m,(δ m).ne_zero,(P.mem_inducingCharacterSpace hp δ μ).mp x.property m,?_⟩
      change σ (P.zeroDirection.normalizerTwist hL hp (P.zeroLeviNormalizer hp m)).val y.val = _
      rw [P.normalizerTwist_zeroDirection]
      exact (P.mem_inducingCharacterSpace hp δ μ').mp y.property m
    · intro k hk
      obtain ⟨c,hc,he,hf⟩ := hs k hk
      refine ⟨c,hc,he,?_⟩
      change σ (P.zeroDirection.normalizerTwist hL hp k).val y.val = _
      rwa [P.normalizerTwist_zeroDirection]
  let D : h.MatchedLines h' := ⟨P.zeroDirection,x,y,hx,hy,hm⟩
  obtain ⟨C,he,-⟩ := D.comparison
  change C.direction = P.zeroDirection at he
  have hl (X : Q.levi.group.kAlgebra) (v : μ.module.Space) :
      C.equiv (μ.module.lieAction X v) = μ'.module.lieAction X (C.equiv v) := by
    have ht := C.lie X v
    rwa [he,P.compactLieTwist_zeroDirection] at ht
  refine ⟨C.equiv,VoganCompactType.group_intertwines_of_normalizer C.equiv.toLinearMap hp ?_
    (fun Y => hl _),hl⟩
  intro k v
  have ht := C.action k v
  rwa [he,P.normalizerTwist_zeroDirection] at ht

set_option quotPrecheck false in
local notation "H" => P.singularStabilizer hp δ

private theorem exists_singularCharacter :
    ∃ χ : H →* ℂˣ, ∃ x : P.inducingCharacterSpace hp δ μ, x ≠ 0 ∧
      ∀ k : H, ρ k.val x.val = (χ k : ℂ) • x.val := by
  obtain ⟨x,hx,-⟩ := finrank_eq_one_iff'.mp h.inducingCharacterSpace_finrank_one
  have hn : x.val ≠ 0 := fun he => hx (Subtype.ext he)
  choose c hc using fun k : H => h.stabilizer_scalar x hx k.property.2
  have ne (k : H) : c k ≠ 0 := by
    intro he
    have hf := congrArg (ρ k.val.val⁻¹) (hc k)
    rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one,Module.End.one_apply,
      he,zero_smul,map_zero] at hf
    exact hn hf
  let χ : H →* ℂˣ :=
    { toFun k := Units.mk0 _ (ne k)
      map_one' := by
        apply Units.ext
        change c 1 = 1
        apply smul_left_injective ℂ hn
        dsimp only
        rw [← hc,one_smul,Subgroup.coe_one,Subgroup.coe_one,map_one,Module.End.one_apply]
      map_mul' k j := by
        apply Units.ext
        change c (k * j) = c k * c j
        apply smul_left_injective ℂ hn
        dsimp only
        rw [← hc,Subgroup.coe_mul,Subgroup.coe_mul,map_mul,Module.End.mul_apply,hc,map_smul,
          hc,smul_smul,mul_comm] }
  exact ⟨χ,x,hx,hc⟩

/-- The action of the stabilizing singular rotations on the inducing line. -/
def singularCharacter : H →* ℂˣ := h.exists_singularCharacter.choose

theorem singularCharacter_spec :
    ∃ x : P.inducingCharacterSpace hp δ μ, x ≠ 0 ∧
      ∀ k : H, ρ k.val x.val = (h.singularCharacter k : ℂ) • x.val :=
  h.exists_singularCharacter.choose_spec

theorem equivalent_of_singularCharacter_eq (he : h.singularCharacter = h'.singularCharacter) :
    μ.module.IsEquivalent μ'.module := by
  obtain ⟨x,hx,hf⟩ := h.singularCharacter_spec
  obtain ⟨y,hy,hg⟩ := h'.singularCharacter_spec
  refine h.equivalent_of_singular_scalars h' x y hx hy (fun k hk => ?_)
  let j : H := ⟨k,hk⟩
  refine ⟨_,(h.singularCharacter j).ne_zero,hf j,?_⟩
  rw [he]
  exact hg j

end VoganCharacterData.IsFineCompactLabel
end Langlands.RealReductive
