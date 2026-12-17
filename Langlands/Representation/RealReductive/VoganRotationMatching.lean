import Langlands.Representation.RealReductive.VoganPhaseNormalizer
import Langlands.Representation.RealReductive.VoganSingularEigenvector

/-! # Matching the two actions of the singular rotation subgroup -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive
open Module
universe u v w w'

section
variable {K V W : Type*} [Group K] [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
  (ρ : K →* Module.End ℂ V) (σ : K →* Module.End ℂ W)

private theorem inverse_scalar {k : K} {x : V} {c : ℂ} (hc : c ≠ 0) (he : ρ k x = c • x) :
    ρ k⁻¹ x = c⁻¹ • x := by
  have h := congrArg (ρ k⁻¹) he
  rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one,Module.End.one_apply,map_smul] at h
  exact (inv_smul_smul₀ hc _).symm.trans (congrArg (c⁻¹ • ·) h.symm)

/-- The subgroup whose elements act by the same nonzero scalar on a pair of vectors. -/
def commonScalarSubgroup (x : V) (y : W) : Subgroup K where
  carrier := {k | ∃ c : ℂ, c ≠ 0 ∧ ρ k x = c • x ∧ σ k y = c • y}
  one_mem' := ⟨1,one_ne_zero,by simp,by simp⟩
  mul_mem' := by
    rintro j k ⟨a,ha,hx,hy⟩ ⟨b,hb,hx',hy'⟩
    exact ⟨b*a,mul_ne_zero hb ha,by rw [map_mul,Module.End.mul_apply,hx',map_smul,hx,smul_smul],
      by rw [map_mul,Module.End.mul_apply,hy',map_smul,hy,smul_smul]⟩
  inv_mem' := by
    rintro j ⟨a,ha,hx,hy⟩
    exact ⟨a⁻¹,inv_ne_zero ha,inverse_scalar ρ ha hx,inverse_scalar σ ha hy⟩

end

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}

namespace ParabolicPair
variable (P : ParabolicPair R) (hp : P.IsMinimal)

/-- The compact zero Levi inside the compact Weyl normalizer. -/
def zeroLeviNormalizer (m : P.zeroLeviSubgroup) : P.compactWeylNormalizer := by
  refine ⟨P.zeroLeviToCompact hp m,P.mem_weylNormalizer.mpr
    ⟨(P.zeroLeviToCompact hp m).property,fun X hX => ?_⟩⟩
  have hm := P.zeroLeviSubgroup_le_leviSubgroup m.property
  change R.ad (m : G) X ∈ P.splitPart ∧ R.ad (m : G)⁻¹ X ∈ P.splitPart
  rw [P.mem_leviSubgroup.mp hm X hX,P.mem_leviSubgroup.mp (P.leviSubgroup.inv_mem hm) X hX]
  exact ⟨hX,hX⟩

theorem zeroLeviNormalizer_stabilizes (δ : P.zeroLeviSubgroup →* ℂˣ) (m : P.zeroLeviSubgroup) :
    P.zeroLeviNormalizer hp m ∈ P.characterStabilizer δ := by
  intro j
  change δ (m⁻¹*j*m) = δ j
  rw [map_mul,map_mul,map_inv,mul_comm _ (δ m),← mul_assoc,mul_inv_cancel,one_mul]

variable {P}
theorem IntegralDirection.twist_conjugate (H : P.IntegralDirection) (hR : R.IsInnerType)
    (k : P.compactWeylNormalizer) (m : P.zeroLeviSubgroup) :
    P.compactZeroLeviConjugate (H.normalizerTwist hR hp k) m = P.compactZeroLeviConjugate k m := by
  let j := P.zeroLeviNormalizer hp m
  have hm : (j.val : G) ∈ P.zeroLeviSubgroup := m.property
  have hb : ((k⁻¹*j*k).val : G) ∈ P.zeroLeviSubgroup := P.conj_mem_zeroLeviSubgroup k.property hm
  have he := H.normalizerTwist_fixed hR hp hb
  rw [map_mul,map_mul,map_inv,H.normalizerTwist_fixed hR hp hm] at he
  exact Subtype.ext (congrArg (fun t : P.compactWeylNormalizer => (t.val : G)) he)

theorem IntegralDirection.twist_stabilizes (H : P.IntegralDirection) (hR : R.IsInnerType)
    {δ : P.zeroLeviSubgroup →* ℂˣ} {k : P.compactWeylNormalizer} (hk : k ∈ P.characterStabilizer δ) :
    H.normalizerTwist hR hp k ∈ P.characterStabilizer δ := by
  intro m
  rw [H.twist_conjugate hp hR]
  exact hk m

theorem IntegralDirection.twist_rotation_mem (H : P.IntegralDirection) (hR : R.IsInnerType)
    {δ : P.zeroLeviSubgroup →* ℂˣ} {k : P.compactWeylNormalizer} (hk : k ∈ P.singularRotations hp δ) :
    H.normalizerTwist hR hp k ∈ P.singularRotations hp δ := by
  have hle : P.singularRotations hp δ ≤ (P.singularRotations hp δ).comap
      (H.normalizerTwist hR hp).toMonoidHom := by
    refine (Subgroup.closure_le _).mpr ?_
    rintro _ ⟨a,rfl⟩
    let D := P.rootTriple hp a.property.1.1
    change H.normalizerTwist hR hp D.reflection ∈ P.singularRotations hp δ
    rcases H.normalizerTwist_reflection_or_inv hR hp D a.property.1.1 with he|he <;> rw [he]
    · exact P.singularRotation_mem hp δ a
    · exact (P.singularRotations hp δ).inv_mem (P.singularRotation_mem hp δ a)
  exact hle hk

end ParabolicPair

namespace VoganCharacterData.IsFineCompactLabel
variable {γ : VoganCharacterData R} {Q : VoganThetaParabolic R}
  {P : ParabolicPair Q.levi.group} {δ : P.zeroLeviSubgroup →* ℂˣ} {ν : P.ComplexDual}
  {μ : VoganCompactType.{u,v,w} Q.levi.group} (h : γ.IsFineCompactLabel Q P δ ν μ)
  {μ' : VoganCompactType.{u,v,w'} Q.levi.group} (h' : γ.IsFineCompactLabel Q P δ ν μ')
local notation "N" => P.compactWeylNormalizer
local notation "S" => P.positiveSingularRoots δ
local notation "ρ" => μ.module.groupAction
local notation "σ" => μ'.module.groupAction
set_option quotPrecheck false in
local notation "hp" => h.1.1.isMinimal
set_option quotPrecheck false in
local notation "hL" => Q.levi_isInnerType (connectedRealPointsInnerType A G R γ.connectedRealPoints)
set_option quotPrecheck false in
local notation "T" => P.singularRotations hp δ
set_option quotPrecheck false in
local notation "r" => P.singularRotation hp δ
variable {x : P.inducingCharacterSpace h.1.1.isMinimal δ μ} {y : P.inducingCharacterSpace h.1.1.isMinimal δ μ'}

/-- The common scalar subgroup for a pair of vectors after twisting the second action. -/
def matchedSubgroup (H : P.IntegralDirection) (v : μ.module.Space) (w : μ'.module.Space) : Subgroup N :=
  commonScalarSubgroup ((ρ).comp (N).subtype) ((σ).comp ((N).subtype.comp
    (H.normalizerTwist hL hp).toMonoidHom)) v w

set_option maxHeartbeats 800000 in
private theorem matching_rotation_coordinate (e : h.SingularEigenvector x) (f : h'.SingularEigenvector y)
    (a : S) : ∃ n : ℤ, ∀ H : P.IntegralDirection, a.val H.point = (n : ℝ) →
      r a ∈ h.matchedSubgroup (μ' := μ') H e.vector f.vector := by
  obtain ⟨c,hc,he⟩ := e.eigen a
  obtain ⟨d,hd,hf⟩ := f.eigen a
  have hne : c ≠ 0 := by intro hz; simp [hz] at hc
  let D := P.rootTriple hp a.property.1.1
  have step (n : ℤ) (hn : σ ((D.reflection^2)^n * D.reflection).val f.vector = c • f.vector) :
      ∀ H : P.IntegralDirection, a.val H.point = (n : ℝ) →
        r a ∈ h.matchedSubgroup (μ' := μ') H e.vector f.vector := by
    intro H hH
    refine ⟨c,hne,he,?_⟩
    change σ (H.normalizerTwist hL hp D.reflection).val f.vector = _
    rw [H.normalizerTwist_reflection hL hp D n hH]
    exact hn
  change σ D.reflection.val f.vector = d • f.vector at hf
  rcases eq_or_eq_neg_of_sq_eq_sq _ _ (hc.trans hd.symm) with hcd|hcd
  · exact ⟨0,step 0 (by rw [zpow_zero,one_mul,hf,hcd])⟩
  · refine ⟨1,step 1 ?_⟩
    rw [zpow_one,sq,Subgroup.coe_mul,Subgroup.coe_mul,map_mul,map_mul,Module.End.mul_apply,
      Module.End.mul_apply,hf,map_smul,hf,smul_smul,← sq,hd,map_smul,hf,neg_one_smul,hcd,neg_smul]

/-- Prescribe the direction root by root to make both joint eigenvectors
transform by the same scalar under every singular rotation product. -/
theorem match_rotations (e : h.SingularEigenvector x) (f : h'.SingularEigenvector y) :
    ∃ H : P.IntegralDirection, (T) ≤ h.matchedSubgroup (μ' := μ') H e.vector f.vector := by
  choose d hd using h.matching_rotation_coordinate h' e f
  obtain ⟨H,hH⟩ := h.exists_singular_direction d
  refine ⟨H,(Subgroup.closure_le _).mpr ?_⟩
  rintro _ ⟨a,rfl⟩
  exact hd a H (hH a)

set_option maxHeartbeats 900000 in
include h' in
/-- On the intersection with the character stabilizer, the common scalars
for the two eigenvectors are also the scalars on the two inducing lines. -/
theorem match_singular_stabilizers (hx : x ≠ 0) (hy : y ≠ 0) :
    ∃ H : P.IntegralDirection, (T) ⊓ P.characterStabilizer δ ≤
      h.matchedSubgroup (μ' := μ') H x.val y.val := by
  obtain ⟨e⟩ := h.exists_singularEigenvector x hx
  obtain ⟨f⟩ := h'.exists_singularEigenvector y hy
  obtain ⟨H,hH⟩ := h.match_rotations h' e f
  refine ⟨H,?_⟩
  rintro k ⟨ht,hk⟩
  obtain ⟨c,hc,he,hf⟩ := hH ht
  obtain ⟨a,ha⟩ := h.stabilizer_scalar x hx hk
  obtain ⟨b,hb⟩ := h'.stabilizer_scalar y hy (H.twist_stabilizes hp hL hk)
  have hca : a = c := smul_left_injective ℂ e.nonzero ((e.extend k ht a ha).symm.trans he)
  have hcb : b = c := smul_left_injective ℂ f.nonzero
    ((f.extend _ (H.twist_rotation_mem hp hL ht) b hb).symm.trans hf)
  exact ⟨c,hc,hca ▸ ha,hcb ▸ hb⟩

end VoganCharacterData.IsFineCompactLabel
end Langlands.RealReductive
