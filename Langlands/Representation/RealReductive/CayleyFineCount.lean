import Langlands.Representation.RealReductive.CayleyFineSeparation
import Langlands.Representation.RealReductive.VoganFineCoverage

/-! # Bounding fine labels by the split actions of the singular stabilizer -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Langlands.RealReductive
open Module
universe u v w

/-- Distinct characters with common restriction to the kernel of a finite
quotient are bounded in number by the order of the quotient. -/
theorem card_le_of_equal_on_kernel {H B ι : Type*} [Group H] [Group B] [Finite B] [Finite ι]
    (f : H →* B) (hf : Function.Surjective f) (χ : ι → H →* ℂˣ) (hi : Function.Injective χ)
    (hk : ∀ i j, ∀ k ∈ f.ker, χ i k = χ j k) : Nat.card ι ≤ Nat.card B := by
  classical
  let := Fintype.ofFinite B
  let := Fintype.ofFinite ι
  cases isEmpty_or_nonempty ι with
  | inl he => simp
  | inr hn =>
    obtain ⟨a⟩ := hn
    let r : ι → {g : H →* ℂˣ // f.ker ≤ g.ker} := fun i =>
      ⟨χ i / χ a,fun k h => MonoidHom.mem_ker.mpr (div_eq_one.mpr (hk i a k h))⟩
    let e := f.liftOfSurjective (G₃ := ℂˣ) hf
    let p : ι → B →* ℂ := fun i => (Units.coeHom ℂ).comp (e (r i))
    have hj : Function.Injective p := by
      intro i j he
      have he' : e (r i) = e (r j) := MonoidHom.ext fun b => Units.ext (DFunLike.congr_fun he b)
      have hr : χ i / χ a = χ j / χ a := congrArg Subtype.val (e.injective he')
      exact hi (div_left_inj.mp hr)
    simpa only [Nat.card_eq_fintype_card,finrank_pi] using
      ((linearIndependent_monoidHom B ℂ).comp p hj).fintype_card_le_finrank

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
namespace ParabolicPair
variable (P : ParabolicPair R)

/-- The action on the split algebra of a subgroup of the compact normalizer. -/
def splitActionHom (H : Subgroup P.compactWeylNormalizer) : H →* (P.splitPart ≃ₗ[ℝ] P.splitPart) :=
  MonoidHom.mk' (fun k => P.compactSplitAction k.val) fun j k =>
    LinearEquiv.ext (P.compactSplitAction_mul j.val k.val)

theorem finite_range_splitActionHom (hR : R.IsInnerType) (H : Subgroup P.compactWeylNormalizer) :
    Finite (P.splitActionHom H).range := by
  let f := P.splitActionHom H
  let V := {α : Module.Dual ℝ P.splitPart // P.rootSpace α ≠ ⊥}
  let : Finite P.positiveRoots := P.positiveRoots_finite.to_subtype
  let : Finite V := P.finite_rootSpace_ne_bot.to_subtype
  choose k hk using (fun x : f.range => x.property)
  let t : f.range → P.positiveRoots → V := fun x a =>
    ⟨_,(P.compactRootAction_isRoot (k x).val a.property.1).2⟩
  refine Finite.of_injective t ?_
  intro x y he
  have hz : (((k y).val⁻¹ * (k x).val).val : G) ∈ P.zeroLeviSubgroup := by
    apply P.mem_zeroLevi_of_positive hR
    intro α ha
    have hα : P.compactRootAction (k x).val α = P.compactRootAction (k y).val α :=
      congrArg Subtype.val (congrFun he ⟨_,ha⟩)
    rw [P.compactRootAction_mul,hα,P.compactRootAction_inv,LinearEquiv.symm_apply_apply]
    exact ha.2
  have hf : f ((k y)⁻¹ * k x) = 1 := by
    apply LinearEquiv.ext
    intro X
    exact Subtype.ext ((P.mem_leviSubgroup.mp hz.1) _ X.property)
  rw [map_mul,map_inv,inv_mul_eq_one] at hf
  exact Subtype.ext ((hk x).symm.trans (hf.symm.trans (hk y)))

/-- The finite split action group from the stabilizing singular rotations. -/
def singularSplitGroup (hp : P.IsMinimal) (δ : P.zeroLeviSubgroup →* ℂˣ) :
    Subgroup (P.splitPart ≃ₗ[ℝ] P.splitPart) := (P.splitActionHom (P.singularStabilizer hp δ)).range
end ParabolicPair

namespace VoganCharacterData
variable {γ : VoganCharacterData R} {Q : VoganThetaParabolic R} {P : ParabolicPair Q.levi.group}
  {δ : P.zeroLeviSubgroup →* ℂˣ} {ν : P.ComplexDual}
local notation "L" => Q.levi.group

theorem IsFineCompactLabel.singularCharacter_kernel {μ : VoganCompactType.{u,v,w} L}
    (h : γ.IsFineCompactLabel Q P δ ν μ) (k : P.singularStabilizer h.1.1.isMinimal δ)
    (m : P.zeroLeviSubgroup) (hm : (m : R.complexLieNormalizer Q.lie) = k.val.val.val) :
    h.singularCharacter k = δ m := by
  obtain ⟨x,hx,he⟩ := h.singularCharacter_spec
  have hf := (P.mem_inducingCharacterSpace h.1.1.isMinimal δ μ).mp x.property m
  have hmk : P.zeroLeviToCompact h.1.1.isMinimal m = k.val.val := Subtype.ext hm
  rw [hmk,he] at hf
  exact Units.ext (smul_left_injective ℂ (show x.val ≠ 0 from fun e => hx (Subtype.ext e)) hf)

namespace HasThetaStableData
variable (h : γ.HasThetaStableData Q P δ ν)

/-- The number of inequivalent fine compact labels is bounded by the number
of distinct split actions of the stabilizing products of singular rotations. -/
theorem card_le_singularSplitGroup {ι : Type*} [Finite ι] (μ : ι → VoganCompactType.{u,v,w} L)
    (hf : ∀ i, γ.IsFineCompactLabel Q P δ ν (μ i))
    (hi : ∀ i j, (μ i).IsEquivalent (μ j) → i = j) :
    Nat.card ι ≤ Nat.card (P.singularSplitGroup h.isMinimal δ) := by
  let H := P.singularStabilizer h.isMinimal δ
  let f := P.splitActionHom H
  let : Finite f.range := P.finite_range_splitActionHom
    (Q.levi_isInnerType (connectedRealPointsInnerType A G R γ.connectedRealPoints)) H
  change Nat.card ι ≤ Nat.card f.range
  refine card_le_of_equal_on_kernel f.rangeRestrict f.rangeRestrict_surjective
    (fun i => (hf i).singularCharacter) (fun i j he => hi i j
      ((hf i).equivalent_of_singularCharacter_eq (hf j) he)) ?_
  intro i j k hk
  have he : f k = 1 := congrArg Subtype.val (MonoidHom.mem_ker.mp hk)
  have hm : k.val.val.val ∈ P.zeroLeviSubgroup := by
    rw [P.zeroLeviSubgroup_eq_leviSubgroup_inf_maximalCompact h.isMinimal]
    refine ⟨P.mem_leviSubgroup.mpr fun X hX => ?_,k.val.val.property⟩
    exact congrArg (fun e : P.splitPart ≃ₗ[ℝ] P.splitPart => (e ⟨X,hX⟩ : A)) he
  exact ((hf i).singularCharacter_kernel k ⟨_,hm⟩ rfl).trans
    ((hf j).singularCharacter_kernel k ⟨_,hm⟩ rfl).symm

theorem coveredFamily_le_singularSplitGroup :
    (coveredFamily.{u,v,w} h).n ≤ Nat.card (P.singularSplitGroup h.isMinimal δ) := by
  let F := (coveredFamily.{u,v,w} h)
  choose μ hf ho using coveredFamily_covered.{u,v,w} h
  rw [← Nat.card_fin F.n]
  refine h.card_le_singularSplitGroup μ hf ?_
  intro i j he
  exact ((F.inducingIndex_iff (hf i) i).mp (ho i)).symm.trans
    ((F.inducingIndex_congr (hf i) (hf j) he).trans ((F.inducingIndex_iff (hf j) j).mp (ho j)))

end HasThetaStableData
end VoganCharacterData
end Langlands.RealReductive
