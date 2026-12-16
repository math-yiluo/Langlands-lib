import Langlands.Representation.RealReductive.VoganEvenReflection

/-! # Action of the character stabilizer on the even roots -/

noncomputable section
namespace Langlands.RealReductive
open private adjoint_daggerLie_of_mem_maximalCompact from
  Langlands.Representation.RealReductive.RealCartanRootReflection
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}

namespace ParabolicPair
variable (P : ParabolicPair R) (k : P.compactWeylNormalizer)
local notation "V" => Module.Dual ℝ P.splitPart

/-- Forward adjoint action on the split part, with both directions bundled. -/
def compactSplitAction : P.splitPart ≃ₗ[ℝ] P.splitPart where
  toFun X := ⟨R.ad (k.val : G) X, (P.mem_weylNormalizer.mp k.property |>.2 _ X.property).1⟩
  invFun X := ⟨R.ad (k.val : G)⁻¹ X, (P.mem_weylNormalizer.mp k.property |>.2 _ X.property).2⟩
  left_inv X := by
    apply Subtype.ext
    change R.ad (k.val : G)⁻¹ (R.ad (k.val : G) X) = (X : A)
    rw [← R.ad_mul,inv_mul_cancel,R.ad_one]
  right_inv X := by
    apply Subtype.ext
    change R.ad (k.val : G) (R.ad (k.val : G)⁻¹ X) = (X : A)
    rw [← R.ad_mul,mul_inv_cancel,R.ad_one]
  map_add' X Y := Subtype.ext (map_add (R.ad (k.val : G)) (X : A) (Y : A))
  map_smul' a X := Subtype.ext (map_smul (R.ad (k.val : G)) a (X : A))

theorem compactSplitAction_mul (j : P.compactWeylNormalizer) (X : P.splitPart) :
    P.compactSplitAction (k * j) X = P.compactSplitAction k (P.compactSplitAction j X) :=
  Subtype.ext (R.ad_mul (k.val : G) (j.val : G) X)

theorem compactSplitAction_inv : P.compactSplitAction k⁻¹ = (P.compactSplitAction k).symm := by
  ext; rfl

theorem compactSplitAction_lie (X : P.splitPart) :
    P.splitLieInclusion (P.compactSplitAction k X) = R.adjoint (k.val : G) (P.splitLieInclusion X) := by
  apply Subtype.ext
  change R.ad (k.val : G) X = (R.adjoint (k.val : G) (P.splitLieInclusion X) : A)
  rw [R.ad_apply,R.coe_adjoint_apply]; rfl

/-- Contragredient action on restricted roots. -/
def compactRootAction : V ≃ₗ[ℝ] V := (P.compactSplitAction k).symm.dualMap

theorem compactRootAction_apply (α : V) (X : P.splitPart) :
    P.compactRootAction k α X = α ((P.compactSplitAction k).symm X) := rfl

theorem compactRootAction_mul (j : P.compactWeylNormalizer) (α : V) :
    P.compactRootAction (k * j) α = P.compactRootAction k (P.compactRootAction j α) := by
  ext X
  simp only [compactRootAction_apply,← compactSplitAction_inv,mul_inv_rev,compactSplitAction_mul]

theorem compactRootAction_inv : P.compactRootAction k⁻¹ = (P.compactRootAction k).symm := by
  ext α X
  rw [compactRootAction_apply,compactSplitAction_inv]; rfl

theorem compactRootAction_mem {α : V} {Y : R.lieAlgebra} (hy : (Y : A) ∈ P.rootSpace α) :
    (R.adjoint (k.val : G) Y : A) ∈ P.rootSpace (P.compactRootAction k α) := by
  apply P.mem_rootSpace.mpr
  refine ⟨(R.adjoint (k.val : G) Y).property,fun X => ?_⟩
  obtain ⟨H,rfl⟩ := (P.compactSplitAction k).surjective X
  have he : ⁅P.splitLieInclusion H,Y⁆ = α H • Y := Subtype.ext ((P.mem_rootSpace.mp hy).2 H)
  have ha := congrArg (R.adjoint (k.val : G)) he
  rw [R.adjoint_lie,← P.compactSplitAction_lie,map_smul] at ha
  rw [P.compactRootAction_apply,LinearEquiv.symm_apply_apply]
  exact congrArg Subtype.val ha

theorem compactRootAction_isRoot {α : V} (ha : P.IsRoot α) : P.IsRoot (P.compactRootAction k α) := by
  obtain ⟨Y,hy,hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot ha.2
  let Z : R.lieAlgebra := ⟨Y,(P.mem_rootSpace.mp hy).1⟩
  refine ⟨(P.compactRootAction k).map_ne_zero_iff.mpr ha.1,fun he => hn ?_⟩
  have hz := P.compactRootAction_mem k (Y := Z) hy
  rw [he,Submodule.mem_bot] at hz
  have h0 : R.adjoint (k.val : G) Z = 0 := Subtype.ext hz
  exact congrArg Subtype.val ((R.adjoint (k.val : G)).map_eq_zero_iff.mp h0)

theorem compactRootAction_reduced {α : V} (ha : P.IsReducedRoot α) :
    P.IsReducedRoot (P.compactRootAction k α) := by
  refine ⟨P.compactRootAction_isRoot k ha.1,fun he => ha.2 ?_⟩
  have hh := P.compactRootAction_isRoot k⁻¹ he
  rwa [map_smul,P.compactRootAction_inv,LinearEquiv.symm_apply_apply] at hh

end ParabolicPair

namespace VoganRealRootTriple
variable {P : ParabolicPair R} {α : Module.Dual ℝ P.splitPart} (D : VoganRealRootTriple P α)
  (k : P.compactWeylNormalizer)

/-- Transport the root vector and its normalized coroot simultaneously. -/
def translate : VoganRealRootTriple P (P.compactRootAction k α) where
  positive := R.adjoint (k.val : G) D.positive
  positive_mem := P.compactRootAction_mem k D.positive_mem
  coroot := P.compactSplitAction k D.coroot
  coroot_value := by rw [P.compactRootAction_apply,LinearEquiv.symm_apply_apply,D.coroot_value]
  bracket := by
    have he : ⁅D.positive,-R.lieCartan D.positive⁆ = P.splitLieInclusion D.coroot := Subtype.ext D.bracket
    have ha := congrArg (R.adjoint (k.val : G)) he
    rw [R.adjoint_lie,← P.compactSplitAction_lie,map_neg,RealReductiveGroup.lieCartan,
      LinearMap.neg_apply,map_neg,adjoint_daggerLie_of_mem_maximalCompact k.val.property] at ha
    exact congrArg Subtype.val ha

theorem translate_sign : (D.translate k).sign = P.compactZeroLeviConjugate k⁻¹ D.sign := by
  have he : (D.translate k).splitTriple.compactDirection =
      R.adjoint (k.val : G) D.splitTriple.compactDirection := by
    change R.adjoint (k.val : G) D.positive - R.daggerLie (R.adjoint (k.val : G) D.positive) =
      R.adjoint (k.val : G) (D.positive - R.daggerLie D.positive)
    rw [map_sub,adjoint_daggerLie_of_mem_maximalCompact k.val.property]
  apply Subtype.ext
  change (D.translate k).splitTriple.corootSign = ((k.val : G)⁻¹)⁻¹ * D.splitTriple.corootSign * (k.val : G)⁻¹
  rw [inv_inv,(D.translate k).splitTriple.corootSign_eq_exp,D.splitTriple.corootSign_eq_exp,
    he,← map_smul,R.exp_adjoint_eq]

theorem compactSplitAction_reflection (X : P.splitPart) :
    P.compactSplitAction D.reflection X = X - α X • D.coroot := Subtype.ext (D.ad_reflection X)

theorem compactRootAction_reflection (β : Module.Dual ℝ P.splitPart) :
    P.compactRootAction D.reflection β = β - β D.coroot • α := by
  ext X
  obtain ⟨Y,rfl⟩ := (P.compactSplitAction D.reflection).surjective X
  rw [P.compactRootAction_apply,LinearEquiv.symm_apply_apply,D.compactSplitAction_reflection]
  simp only [LinearMap.sub_apply,LinearMap.smul_apply,map_sub,map_smul,smul_eq_mul,D.coroot_value]
  ring

@[simp] theorem reflection_self : P.compactRootAction D.reflection α = -α := by
  rw [D.compactRootAction_reflection,D.coroot_value,two_smul]; abel

end VoganRealRootTriple

theorem ParabolicPair.IsEvenRoot.translate {P : ParabolicPair R} {δ : P.zeroLeviSubgroup →* ℂˣ}
    {α : Module.Dual ℝ P.splitPart} (ha : P.IsEvenRoot δ α) {k : P.compactWeylNormalizer}
    (hk : k ∈ P.characterStabilizer δ) : P.IsEvenRoot δ (P.compactRootAction k α) := by
  obtain ⟨hr,D,hd⟩ := ha
  refine ⟨P.compactRootAction_reduced k hr,D.translate k,?_⟩
  rw [D.translate_sign]
  exact ((P.characterStabilizer δ).inv_mem hk D.sign).trans hd

theorem ParabolicPair.IsEvenRoot.neg {P : ParabolicPair R} {δ : P.zeroLeviSubgroup →* ℂˣ}
    {α : Module.Dual ℝ P.splitPart} (ha : P.IsEvenRoot δ α) : P.IsEvenRoot δ (-α) := by
  obtain ⟨hr,D,hd⟩ := ha
  rw [← D.reflection_self]
  refine ⟨P.compactRootAction_reduced D.reflection hr,D.translate D.reflection,?_⟩
  have he : P.compactZeroLeviConjugate D.reflection⁻¹ D.sign = D.sign := by
    apply Subtype.ext
    change ((D.reflection.val : G)⁻¹)⁻¹ * D.sign * (D.reflection.val : G)⁻¹ = (D.sign : G)
    rw [← D.reflection_sq]; group
  rw [D.translate_sign,he,hd]

end Langlands.RealReductive
