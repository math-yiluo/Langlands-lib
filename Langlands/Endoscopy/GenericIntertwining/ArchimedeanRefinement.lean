import Langlands.Endoscopy.GenericIntertwining.ArchimedeanAlignment

/-! # The Weyl quotient of a refinement of a real parabolic -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive
open scoped Pointwise

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R} {Q S : ParabolicPair P.zeroLevi}

namespace WeylLift

private def includeLevi (P : ParabolicPair R) (Q : ParabolicPair P.zeroLevi) :
    Q.zeroLeviSubgroup ≃ₜ* (P.refinement Q).zeroLeviSubgroup where
  toMulEquiv := P.refinementZeroLeviEquiv Q
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := (continuous_subtype_val.subtype_mk _).subtype_mk _

private theorem split_exp (X : Q.splitPart) (Y : P.splitPart) :
    (P.refinement Q).coverA (MonoidHom.id G) (P.refinementSplitEquiv Q (X, Y)) =
      ((Q.coverA (MonoidHom.id P.zeroLeviSubgroup) X : P.zeroLeviSubgroup) : G) *
        P.coverA (MonoidHom.id G) Y := by
  simp only [ParabolicPair.coverA_id, ← ParabolicPair.coe_splitPartExp]
  exact P.coe_refinement_splitPartExp Q X Y

variable (w : WeylLift Q S)

/-- Lift an inner Weyl representative through the zero Levi of the outer pair. -/
def ambient : WeylLift (P.refinement Q) (P.refinement S) where
  rep := w.rep
  levi := (includeLevi P S).symm.trans (w.levi.trans (includeLevi P Q))
  split := (P.refinementSplitEquiv S).symm.trans
    ((w.split.prodCongr (LinearEquiv.refl ℝ P.splitPart)).trans (P.refinementSplitEquiv Q))
  conjM m := congrArg Subtype.val (w.conjM ((P.refinementZeroLeviEquiv S).symm m))
  conjA Z := by
    obtain ⟨⟨X, Y⟩, rfl⟩ := (P.refinementSplitEquiv S).surjective Z
    simp only [LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
      LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply, split_exp]
    rw [w.conjA, Subgroup.coe_mul, Subgroup.coe_mul, Subgroup.coe_inv,
      mul_assoc _ (w.rep : G) _, (P.commute_coverA_id w.rep Y).eq]
    group

theorem ambient_act (σ : HilbertRepresentation.{v,b} Q.zeroLeviSubgroup) :
    w.ambient.act (P.refinementCoefficient Q σ) = P.refinementCoefficient S (w.act σ) := rfl

theorem ambient_parameter (ν : Q.ComplexDual) (η : P.ComplexDual) :
    w.ambient.parameter (P.parabolicRefinementParameter Q ν η) =
      P.parabolicRefinementParameter S (w.parameter ν) η := by
  apply LinearMap.ext
  intro Z
  obtain ⟨⟨X, Y⟩, rfl⟩ := (P.refinementSplitEquiv S).surjective Z
  change P.parabolicRefinementParameter Q ν η (w.ambient.split _) =
    P.parabolicRefinementParameter S (w.parameter ν) η (P.refinementSplitEquiv S (X, Y))
  simp only [ambient, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    LinearEquiv.prodCongr_apply, LinearEquiv.refl_apply, ParabolicPair.parabolicRefinementParameter_apply]
  rfl

private theorem radical_decompose {g : G} (hg : g ∈ radical (P.refinement S)) :
    ∃ y : radical S, ∃ n : G, n ∈ P.nilradicalSubgroup ∧ ((y : P.zeroLeviSubgroup) : G) * n = g := by
  change g ∈ ((P.refinement S).coverN (MonoidHom.id G) : Set G) at hg
  rw [ParabolicPair.coverN_id, P.refinement_nilradicalSubgroup] at hg
  obtain ⟨_, ⟨y, hy, rfl⟩, n, hn, e⟩ := hg
  exact ⟨⟨y, by rw [radical, S.coverN_id]; exact hy⟩, n, hn, e⟩

private theorem radical_iff (m : P.zeroLeviSubgroup) :
    (m : G) ∈ radical (P.refinement Q) ↔ m ∈ radical Q := by
  refine ⟨fun h => ?_, fun h => P.coe_mem_refinement_coverN_id Q ⟨m, h⟩⟩
  obtain ⟨y, n, hn, e⟩ := radical_decompose h
  have he : (y : P.zeroLeviSubgroup) = m := by
    apply Subtype.ext
    apply R.toUnits_injective
    apply Units.ext
    have h₁ := P.leviProjection_mul
      (P.toUnits_mem_leviUnits_iff.mpr (y : P.zeroLeviSubgroup).property.fst)
      (P.toUnits_mem_contractUnits_iff.mpr hn)
    have h₂ := P.leviProjection_mul (P.toUnits_mem_leviUnits_iff.mpr m.property.fst)
      P.contractUnits.one_mem
    rw [← map_mul, e] at h₁
    rw [mul_one] at h₂
    exact h₁.symm.trans h₂
  exact he ▸ y.property

private def includeRadical (y : radical S) : radical (P.refinement S) :=
  ⟨_, P.coe_mem_refinement_coverN_id S y⟩

private theorem rel_iff (x y : radical S) :
    Quotient.mk _ (includeRadical x) = (Quotient.mk _ (includeRadical y) : w.ambient.domain) ↔
    Quotient.mk _ x = (Quotient.mk _ y : w.domain) := by
  rw [Quotient.eq, Quotient.eq, QuotientGroup.rightRel_apply, QuotientGroup.rightRel_apply]
  exact radical_iff (Q := Q) (w.rep⁻¹ * ((y : P.zeroLeviSubgroup) * (x : P.zeroLeviSubgroup)⁻¹) *
    (w.rep⁻¹)⁻¹)

/-- On radical classes the chart is induced by inclusion of the inner radical. -/
def inclusion : w.domain → w.ambient.domain :=
  Quotient.lift (fun x => Quotient.mk _ (includeRadical x))
    (fun x y h => (w.rel_iff x y).mpr (Quotient.sound h))

theorem inclusion_bijective : Function.Bijective w.inclusion := by
  constructor
  · intro x y
    induction x using Quotient.inductionOn with
    | _ x =>
      induction y using Quotient.inductionOn with
      | _ y => exact (w.rel_iff x y).mp
  · intro q
    induction q using Quotient.inductionOn with
    | _ t =>
      obtain ⟨y, n, hn, e⟩ := radical_decompose t.property
      refine ⟨Quotient.mk _ y, Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)⟩
      change (w.rep : G)⁻¹ * ((t : G) * ((y : P.zeroLeviSubgroup) : G)⁻¹) * ((w.rep : G)⁻¹)⁻¹ ∈
        radical (P.refinement Q)
      rw [← e, inv_inv, radical, ParabolicPair.coverN_id]
      apply P.nilradicalSubgroup_le_refinement Q
      apply P.inv_mul_mul_mem_nilradicalSubgroup w.rep
      simpa only [Subgroup.coe_inv, inv_inv] using
        P.inv_mul_mul_mem_nilradicalSubgroup (y : P.zeroLeviSubgroup)⁻¹ hn

def quotientEquiv : w.domain ≃ w.ambient.domain := Equiv.ofBijective w.inclusion w.inclusion_bijective

end WeylLift
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
