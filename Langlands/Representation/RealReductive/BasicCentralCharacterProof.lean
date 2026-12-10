import Langlands.Representation.RealReductive.BasicCentralCharacterStatement
import Langlands.Representation.RealReductive.InductionExtension
import Langlands.Representation.RealReductive.ZeroGroupCentre

/-! # The central character of normalized induction -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive

open Langlands.Archimedean Langlands.LinearLieGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

namespace ParabolicPair

variable {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

private theorem center_le_leviSubgroup : Subgroup.center G ≤ P.leviSubgroup := by
  intro z hz
  apply P.toUnits_mem_leviUnits_iff.mp
  exact ⟨⟨z, rfl⟩, fun H hH => R.commute_toUnits_of_mem_center hz ⟨H, P.splitPart_le hH⟩⟩

private def centerInLevi : Subgroup.center G →* P.leviSubgroup :=
  Subgroup.inclusion P.center_le_leviSubgroup

private theorem splitCoord_mem_lieSplitComponent (hR : R.IsInnerType) (z : Subgroup.center G) :
    (⟨P.splitCoord (P.centerInLevi z), P.splitPart_le (P.splitCoord (P.centerInLevi z)).2⟩ :
      R.lieAlgebra) ∈ R.lieSplitComponent := by
  let k := R.zeroProjection hR (z : G)
  let a := R.splitProjection hR (z : G)
  have hza : (k : G) * (a : G) = z := R.zeroProjection_mul_splitProjection hR z
  have hk : (k : G) ∈ Subgroup.center G := by
    rw [eq_mul_inv_of_mul_eq hza]
    exact (Subgroup.center G).mul_mem z.2
      ((Subgroup.center G).inv_mem (R.splitComponent_le_center hR a.2))
  let kLevi : P.leviSubgroup := ⟨k, P.center_le_leviSubgroup hk⟩
  have hkM : (kLevi : G) ∈ P.zeroLeviSubgroup :=
    ⟨kLevi.2, fun χ hχ => P.sq_eq_one_of_mem_maximalCompact χ hχ kLevi
      (R.mem_maximalCompact_of_mem_center hR hk k.2)⟩
  obtain ⟨X, hX, hexp⟩ := R.mem_splitComponent.mp a.2
  have hX' := R.mem_lieSplitComponent_iff_commute.mp hX
  let H : P.splitPart := ⟨X, P.mem_splitPart X X.2 hX'.1 fun Y hY _ => (hX'.2 ⟨Y, hY⟩).eq⟩
  have hLevi : P.centerInLevi z = kLevi * P.splitPartExp H := by
    apply Subtype.ext
    change (z : G) = (k : G) * R.exp X
    rw [hexp]
    exact hza.symm
  simpa only [hLevi, P.splitCoord_mul_splitPartExp hkM] using hX

private theorem rho_eq_zero_of_mem_lieSplitComponent (H : P.splitPart)
    (hH : (⟨H, P.splitPart_le H.2⟩ : R.lieAlgebra) ∈ R.lieSplitComponent) :
    P.rho H = 0 := by
  have hroot (α : Module.Dual ℝ P.splitPart) (hα : α ∈ P.positiveRoots) : α H = 0 := by
    obtain ⟨Y, hY, hY0⟩ := (P.rootSpace α).ne_bot_iff.mp hα.1.2
    rcases (Submodule.mem_inf.mp hY) with ⟨hYg, hYker⟩
    have h := (Submodule.mem_iInf _).mp hYker H
    rw [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.sub_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, LinearMap.smul_apply, LinearMap.id_apply] at h
    have hc := (R.commute_of_mem_lieSplitComponent hH ⟨Y, hYg⟩).eq
    change (H : 𝔸) * Y = Y * (H : 𝔸) at hc
    rw [hc, sub_self, zero_sub, neg_eq_zero] at h
    exact (smul_eq_zero.mp h).resolve_right hY0
  rw [ParabolicPair.rho, LinearMap.smul_apply]
  suffices (∑ᶠ α ∈ P.positiveRoots, (Module.finrank ℝ (P.rootSpace α) : ℝ) • α) H = 0 by
    rw [this, smul_zero]
  apply finsum_mem_induction (fun f : Module.Dual ℝ P.splitPart => f H = 0)
  · rfl
  · intro f g hf hg
    simp [hf, hg]
  · intro α hα
    simp [hroot α hα]

private theorem normalizedInductionRep_center_apply
    (δ : HilbertRepresentation.{v, w} P.zeroLeviSubgroup) (ν : P.ComplexDual)
    (z : Subgroup.center G) (c : ℂ)
    (h : ∀ x : δ.Space, P.inducingRep δ ν
      ⟨z, P.leviSubgroup_le_inducingSubgroup (P.center_le_leviSubgroup z.2)⟩ x = c • x)
    (x : P.normalizedInductionSpace δ ν) :
    P.normalizedInductionRep δ ν z x = c • x := by
  let s : P.inducingSubgroup :=
    ⟨z, P.leviSubgroup_le_inducingSubgroup (P.center_le_leviSubgroup z.2)⟩
  have hOp : P.normalizedInductionRep δ ν z = c • ContinuousLinearMap.id ℂ _ := by
    apply P.ext_of_normalizedInductionEmbed δ ν
    intro F
    rw [P.normalizedInductionRep_embed]
    have hF : P.normalizedInductionTranslation δ ν z F = c • F := by
      apply Subtype.ext
      funext y
      have hcov := P.apply_mul_inducing_of_mem_normalizedInductionSmooth δ ν F.2 y s⁻¹
      rw [inv_inv, h] at hcov
      change F.1 ((z : G)⁻¹ * y) = c • F.1 y
      rw [← Subgroup.mem_center_iff.mp ((Subgroup.center G).inv_mem z.2) y]
      exact hcov
    rw [hF, map_smul]
    rfl
  rw [hOp]
  rfl

end ParabolicPair

/-- The centre acts on normalized induction and on its Hilbert subquotients by the product of
the inducing central character and the exponential parameter. -/
theorem basicCentralCharacter (R : RealReductiveGroup 𝔸 G) :
    BasicCentralCharacterStatement.{u, v, w} R := by
  intro hR P
  let L := P.centerInLevi
  let H (z : Subgroup.center G) := P.splitCoord (L z)
  have hH (z : Subgroup.center G) :
      (⟨H z, P.splitPart_le (H z).2⟩ : R.lieAlgebra) ∈ R.lieSplitComponent :=
    P.splitCoord_mem_lieSplitComponent hR z
  let m := (P.zeroLeviPart.comp L).codRestrict (Subgroup.center P.zeroLeviSubgroup) (fun z => by
    have ha : (P.splitPartExp (H z) : G) ∈ Subgroup.center G :=
      R.splitComponent_le_center hR (R.exp_mem_splitComponent (hH z))
    have hm : (z : G) * (P.splitPartExp (H z) : G)⁻¹ ∈ Subgroup.center G :=
      (Subgroup.center G).mul_mem z.2 ((Subgroup.center G).inv_mem ha)
    exact Subgroup.mem_center_iff.mpr fun y =>
      Subtype.ext (Subgroup.mem_center_iff.mp hm (y : G)))
  have hUnique (z : Subgroup.center G) (p : Subgroup.center P.zeroLeviSubgroup × P.splitPart)
      (hp : (z : G) = (p.1.val : G) * (P.splitPartExp p.2 : G)) : p = (m z, H z) := by
    let mLevi : P.leviSubgroup := ⟨p.1.val, p.1.val.2.1⟩
    have he : L z = mLevi * P.splitPartExp p.2 := Subtype.ext hp
    apply Prod.ext
    · apply Subtype.ext
      apply Subtype.ext
      change (p.1.val : G) = (P.zeroLeviPart (L z) : G)
      rw [he]
      exact (P.zeroLeviPart_mul_splitPartExp_of_mem (m := mLevi) p.1.val.2 p.2).symm
    · change p.2 = P.splitCoord (L z)
      rw [he, P.splitCoord_mul_splitPartExp (m := mLevi) p.1.val.2]
  dsimp only
  refine ⟨P.center_le_leviSubgroup, ?_, ?_⟩
  · intro z
    exact ⟨(m z, H z), ⟨hH z, (P.zeroLeviPart_mul_splitPartExp (L z)).symm⟩,
      fun p hp => hUnique z p hp.2⟩
  · intro δ ν ωδ hδ
    let ω : Subgroup.center G →* ℂˣ :=
      { toFun := fun z => ωδ (m z) * Units.mk0 _ (Complex.exp_ne_zero (ν (H z)))
        map_one' := Units.ext (by simp [H, P.splitCoord_one])
        map_mul' := fun z z' => Units.ext (by
          simp only [map_mul, Units.val_mul, Units.val_mk0, H, P.splitCoord_mul, map_add,
            Complex.exp_add]
          ring) }
    have hω (z : Subgroup.center G) : (ω z : ℂ) = (ωδ (m z) : ℂ) * Complex.exp (ν (H z)) :=
      rfl
    have hπ : HasCentralCharacter R (linearRepresentation (P.normalizedInductionRep δ ν)) ω := by
      intro z x
      apply P.normalizedInductionRep_center_apply
      intro y
      let s : P.inducingSubgroup :=
        ⟨z, P.leviSubgroup_le_inducingSubgroup (P.center_le_leviSubgroup z.2)⟩
      have hs : P.inducingLevi s = L z :=
        Subtype.ext (P.inducingLevi_eq (L z).2 P.nilradicalSubgroup.one_mem (mul_one (z : G)))
      change P.inducingRep δ ν s y = (ω z : ℂ) • y
      rw [P.inducingRep_apply, hs, P.rho_eq_zero_of_mem_lieSplitComponent (H z) (hH z)]
      simp only [Complex.ofReal_zero, add_zero, smul_apply]
      change Complex.exp (ν (H z)) • δ.action (m z).val y = (ω z : ℂ) • y
      rw [hδ, hω, smul_smul, mul_comm]
    refine ⟨ω, ?_, hπ, ?_⟩
    · intro z p hp
      rw [hUnique z p hp.2]
      exact hω z
    · intro Q U hU q _ hq heq z y
      obtain ⟨x, rfl⟩ := hq y
      change Q.action z (q x) = (ω z : ℂ) • q x
      have hx : (⟨P.normalizedInductionRep δ ν z x.val, hU z x⟩ : U) = (ω z : ℂ) • x :=
        Subtype.ext (hπ z x.val)
      calc
        Q.action z (q x) = q ⟨P.normalizedInductionRep δ ν z x.val, hU z x⟩ := (heq z x).symm
        _ = q ((ω z : ℂ) • x) := congrArg (fun t : U => q t) hx
        _ = (ω z : ℂ) • q x := q.map_smul _ _

end Langlands.RealReductive
