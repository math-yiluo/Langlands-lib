import Langlands.Representation.RealReductive.VoganFineEigenspace
import Langlands.Representation.RealReductive.VoganCorootSigns

/-! # Even root reflections on the inducing character space -/

noncomputable section
open scoped Real
namespace Langlands.RealReductive
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}

namespace ParabolicPair
variable (P : ParabolicPair R) (δ : P.zeroLeviSubgroup →* ℂˣ)

/-- Conjugation of the zero Levi by the inverse of a compact normalizer element. -/
def compactZeroLeviConjugate (k : P.compactWeylNormalizer) (m : P.zeroLeviSubgroup) : P.zeroLeviSubgroup :=
  ⟨(k.val : G)⁻¹ * m * (k.val : G),P.conj_mem_zeroLeviSubgroup k.property m.property⟩

@[simp] theorem compactZeroLeviConjugate_one (m : P.zeroLeviSubgroup) : P.compactZeroLeviConjugate 1 m = m := by
  apply Subtype.ext
  change (1 : G)⁻¹ * m * 1 = m
  simp

theorem compactZeroLeviConjugate_mul (k j : P.compactWeylNormalizer) (m : P.zeroLeviSubgroup) :
    P.compactZeroLeviConjugate (k * j) m = P.compactZeroLeviConjugate j (P.compactZeroLeviConjugate k m) := by
  apply Subtype.ext
  simp only [compactZeroLeviConjugate,Subgroup.coe_mul,mul_inv_rev,mul_assoc]

/-- Stabilizer of the inducing character inside the compact Weyl normalizer. -/
def characterStabilizer : Subgroup P.compactWeylNormalizer where
  carrier := {k | ∀ m, δ (P.compactZeroLeviConjugate k m) = δ m}
  one_mem' m := by rw [P.compactZeroLeviConjugate_one]
  mul_mem' {k j} hk hj m := by rw [P.compactZeroLeviConjugate_mul,hj,hk]
  inv_mem' {k} hk m := by
    have he := hk (P.compactZeroLeviConjugate k⁻¹ m)
    rw [← P.compactZeroLeviConjugate_mul,inv_mul_cancel,P.compactZeroLeviConjugate_one] at he
    exact he.symm

theorem mem_characterStabilizer {k : P.compactWeylNormalizer} : k ∈ P.characterStabilizer δ ↔
    P.normalizerCharacter δ k = (Units.coeHom ℂ).comp δ := by
  constructor
  · intro hk
    ext m
    exact congrArg Units.val (hk m)
  · intro he m
    exact Units.ext (DFunLike.congr_fun he m)

/-- One nonzero fixed vector of the specified character detects membership
in the character stabilizer. -/
theorem mem_characterStabilizer_of_fixed (hp : P.IsMinimal) (μ : VoganCompactType.{u,v,w} R)
    {x : μ.module.Space} (hx : x ∈ P.inducingCharacterSpace hp δ μ) (hn : x ≠ 0)
    {k : P.compactWeylNormalizer} (hk : μ.module.groupAction k x = x) : k ∈ P.characterStabilizer δ := by
  rw [P.mem_characterStabilizer]
  ext m
  have he := P.action_normalizerCharacter hp δ μ hx k m
  rw [hk,(P.mem_inducingCharacterSpace hp δ μ).mp hx m] at he
  exact smul_left_injective ℂ hn he.symm

/-- A reduced restricted root whose coroot sign acts trivially on the inducing character. -/
def IsEvenRoot (α : Module.Dual ℝ P.splitPart) : Prop :=
  P.IsReducedRoot α ∧ ∃ D : VoganRealRootTriple P α, δ D.sign = 1

end ParabolicPair

namespace VoganCharacterData.IsFineCompactType
variable {γ : VoganCharacterData R} {Q : VoganThetaParabolic R}
  {P : ParabolicPair Q.levi.group} {δ : P.zeroLeviSubgroup →* ℂˣ} {ν : P.ComplexDual}
  {μ : VoganCompactType.{u,v,w} Q.levi.group} (h : γ.IsFineCompactType Q P δ ν μ)
  {α : Module.Dual ℝ P.splitPart}
local notation "ρ" => μ.module.groupAction
local notation "L" => Q.levi.group

/-- On the inducing character space a quarter turn fixes every vector when
its square acts trivially. The three-frequency property rules out frequency two. -/
theorem reflection_fixed (ha : P.IsReducedRoot α) (D : VoganRealRootTriple P α) (hd : δ D.sign = 1)
    {x : μ.module.Space} (hx : x ∈ P.inducingCharacterSpace h.1.isMinimal δ μ) : ρ D.reflection x = x := by
  have hs : D.reflection.val * D.reflection.val = P.zeroLeviToCompact h.1.isMinimal D.sign :=
    Subtype.ext ((sq _).symm.trans D.reflection_sq)
  have hsq : ρ D.reflection (ρ D.reflection x) = x := by
    rw [← Module.End.mul_apply,← map_mul,hs,(P.mem_inducingCharacterSpace _ δ μ).mp hx,
      hd,Units.val_one,one_smul]
  have hi : (L).maximalCompactOneParameter D.compactGenerator.property (-π / 2) = D.reflection.val⁻¹ := by
    apply Subtype.ext
    change (L).exp ((-π / 2) • (D.compactGenerator : (L).lieAlgebra)) =
      ((L).exp ((π / 2) • (D.compactGenerator : (L).lieAlgebra)))⁻¹
    rw [neg_div,neg_smul,(L).exp_neg]
  have he := congrArg (ρ D.reflection.val⁻¹) hsq
  rw [← Module.End.mul_apply,← map_mul,inv_mul_cancel,map_one,Module.End.one_apply] at he
  have hz : (μ.compactDifferential D.compactGenerator - (0 : ℂ) • 1) x = 0 := by
    rw [zero_smul,sub_zero,h.generator_quarter_turn ha D,LinearMap.smul_apply,LinearMap.sub_apply,hi,← he]
    change (2 : ℂ)⁻¹ • (ρ D.reflection x - ρ D.reflection x) = 0
    rw [sub_self,smul_zero]
  have hact := μ.action_of_eigen D.compactGenerator x 0 hz (π / 2)
  rw [mul_zero,Complex.exp_zero,one_smul] at hact
  exact hact

end VoganCharacterData.IsFineCompactType

/-- Every even root has a reflection lift acting pointwise on the inducing character space. -/
theorem VoganCharacterData.IsFineCompactLabel.even_reflection
    {γ : VoganCharacterData R} {Q : VoganThetaParabolic R}
    {P : ParabolicPair Q.levi.group} {δ : P.zeroLeviSubgroup →* ℂˣ} {ν : P.ComplexDual}
    {μ : VoganCompactType.{u,v,w} Q.levi.group} (h : γ.IsFineCompactLabel Q P δ ν μ)
    {α : Module.Dual ℝ P.splitPart} (ha : P.IsEvenRoot δ α) :
    ∃ D : VoganRealRootTriple P α, D.reflection ∈ P.characterStabilizer δ ∧
      ∀ x ∈ P.inducingCharacterSpace h.1.1.isMinimal δ μ, μ.module.groupAction D.reflection x = x := by
  obtain ⟨har,D,hd⟩ := ha
  obtain ⟨x,hx,he⟩ := h.2
  have hm : x ∈ P.inducingCharacterSpace h.1.1.isMinimal δ μ :=
    (P.mem_inducingCharacterSpace _ _ _).mpr fun m => (he m).choose_spec
  exact ⟨D,P.mem_characterStabilizer_of_fixed δ _ μ hm hx (h.1.reflection_fixed har D hd hm),
    fun _ => h.1.reflection_fixed har D hd⟩

end Langlands.RealReductive
