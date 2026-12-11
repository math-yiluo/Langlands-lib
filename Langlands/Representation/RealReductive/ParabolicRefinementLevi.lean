import Langlands.Representation.RealReductive.ParabolicRefinement

/-! # The split and zero Levi groups of a parabolic refinement -/

set_option autoImplicit false

noncomputable section

open scoped Pointwise

namespace Langlands.RealReductive

open Langlands.LinearLieGroup

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v

namespace ParabolicPair

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R) (Q : ParabolicPair P.zeroLevi)

theorem coe_refinement_splitPartExp (X : Q.splitPart) (Y : P.splitPart) :
    ((P.refinement Q).splitPartExp (P.refinementSplitEquiv Q (X, Y)) : G) =
      (Q.splitPartExp X : P.zeroLeviSubgroup) * (P.splitPartExp Y : G) := by
  have hl := (P.mem_zeroLevi_lieAlgebra_iff_splitProj_eq_zero.mp (Q.splitPart_le X.2)).1
  let Z : R.lieAlgebra := ⟨X, (P.mem_leviLie.mp hl).1⟩
  have hX : R.exp Z = ((Q.splitPartExp X : P.zeroLeviSubgroup) : G) := by
    apply R.toUnits_injective
    rw [Q.coe_splitPartExp, ← P.zeroLevi_toUnits_apply, P.zeroLevi.toUnits_exp, R.toUnits_exp]
  have hc : Commute (Z : 𝔸) (Y : 𝔸) := (P.mem_leviLie.mp hl).2 Y Y.2
  rw [(P.refinement Q).coe_splitPartExp, P.coe_splitPartExp, ← hX, ← R.exp_add_of_commute hc]
  exact congrArg R.exp (Subtype.ext (P.coe_refinementSplitEquiv Q X Y))

theorem refinement_splitSubgroup :
    ((P.refinement Q).splitSubgroup : Set G) =
      (Q.splitSubgroup.map P.zeroLeviSubgroup.subtype : Set G) * (P.splitSubgroup : Set G) := by
  ext g
  constructor
  · intro hg
    obtain ⟨H, hH, rfl⟩ := (P.refinement Q).mem_splitSubgroup.mp hg
    obtain ⟨⟨X, Y⟩, hXY⟩ := (P.refinementSplitEquiv Q).surjective ⟨H, hH⟩
    have h := P.coe_refinement_splitPartExp Q X Y
    rw [hXY, (P.refinement Q).coe_splitPartExp] at h
    exact Set.mem_mul.mpr ⟨_, Subgroup.mem_map.mpr ⟨_, Q.exp_mem_splitSubgroup X.2, rfl⟩,
      _, P.exp_mem_splitSubgroup Y.2, h.symm⟩
  · rintro ⟨_, ⟨m, hm, rfl⟩, _, ha, rfl⟩
    obtain ⟨X, hX, rfl⟩ := Q.mem_splitSubgroup.mp hm
    obtain ⟨Y, hY, rfl⟩ := P.mem_splitSubgroup.mp ha
    change (P.zeroLevi.exp X : G) * R.exp Y ∈ (P.refinement Q).splitSubgroup
    rw [← P.coe_splitPartExp (⟨Y, hY⟩ : P.splitPart),
      ← Q.coe_splitPartExp (⟨X, hX⟩ : Q.splitPart), ← P.coe_refinement_splitPartExp Q,
      (P.refinement Q).coe_splitPartExp]
    exact (P.refinement Q).exp_mem_splitSubgroup (Submodule.coe_mem _)

private theorem mem_refinement_leviSubgroup_iff {g : G} :
    g ∈ (P.refinement Q).leviSubgroup ↔ g ∈ P.leviSubgroup ∧ ∀ X ∈ Q.splitPart, R.ad g X = X := by
  constructor
  · intro h
    exact ⟨fun Y hY => h Y (Submodule.mem_sup_right hY),
      fun X hX => h X (Submodule.mem_sup_left hX)⟩
  · rintro ⟨hP, hQ⟩ Z hZ
    obtain ⟨X, hX, Y, hY, rfl⟩ := Submodule.mem_sup.mp hZ
    rw [map_add, hQ X hX, hP Y hY]

private def refinementLeviInclusion : (P.refinement Q).leviSubgroup →* P.leviSubgroup :=
  Subgroup.inclusion fun _ h => (P.mem_refinement_leviSubgroup_iff Q).mp h |>.1

private def inclusionLeviRefinement : Q.leviSubgroup →* (P.refinement Q).leviSubgroup :=
  MonoidHom.mk' (fun m => ⟨m.val, (P.mem_refinement_leviSubgroup_iff Q).mpr
    ⟨m.val.prop.1, fun X hX => m.prop X hX⟩⟩) fun _ _ => rfl

private theorem ad_splitPartExp_refinement (Y : P.splitPart) (X : Q.splitPart) :
    R.ad (P.splitPartExp Y : G) (X : 𝔸) = X := by
  have hc : Commute (Y : 𝔸) (X : 𝔸) :=
    ((P.mem_zeroLevi_lieAlgebra_iff_splitProj_eq_zero.mp (Q.splitPart_le X.2)).1.2 Y Y.2).symm
  rw [P.coe_splitPartExp, R.ad_apply]
  have he : Commute ((R.toUnits (R.exp ⟨Y, P.splitPart_le Y.2⟩) : 𝔸ˣ) : 𝔸) (X : 𝔸) := by
    rw [R.coe_toUnits_exp]
    exact hc.exp_left
  rw [he.eq, mul_assoc, Units.mul_inv, mul_one]

private def refinementLeviProjection : (P.refinement Q).leviSubgroup →* Q.leviSubgroup :=
  ((P.zeroLeviPart).comp (P.refinementLeviInclusion Q)).codRestrict Q.leviSubgroup (by
    intro z X hX
    let zP := P.refinementLeviInclusion Q z
    have hf := P.zeroLeviPart_mul_splitPartExp zP
    have h : R.ad (zP : G) X = X := (P.mem_refinement_leviSubgroup_iff Q).mp z.prop |>.2 X hX
    change R.ad (P.zeroLeviPart zP : G) X = X
    rw [← hf, R.ad_mul, P.ad_splitPartExp_refinement Q _ ⟨X, hX⟩] at h
    exact h)

private theorem continuous_refinementLeviProjection :
    Continuous (P.refinementLeviProjection Q) := by
  apply Continuous.subtype_mk
  exact P.continuous_zeroLeviPart.comp (continuous_subtype_val.subtype_mk _)

private theorem mem_refinement_zeroLeviSubgroup_iff {g : G} :
    g ∈ (P.refinement Q).zeroLeviSubgroup ↔
      ∃ (hm : g ∈ P.zeroLeviSubgroup), (⟨g, hm⟩ : P.zeroLeviSubgroup) ∈ Q.zeroLeviSubgroup := by
  constructor
  · rintro ⟨hS, hχ⟩
    let z : (P.refinement Q).leviSubgroup := ⟨g, hS⟩
    let zP := P.refinementLeviInclusion Q z
    have hM : g ∈ P.zeroLeviSubgroup := by
      refine ⟨zP.prop, fun χ hc => ?_⟩
      exact hχ (χ.comp (P.refinementLeviInclusion Q))
        (hc.comp (continuous_subtype_val.subtype_mk _))
    have he : (P.zeroLeviPart zP : G) = g := by
      rw [P.coe_zeroLeviPart, P.splitCoord_of_mem (show (zP : G) ∈ P.zeroLeviSubgroup from hM),
        P.splitPartExp_zero, inv_one, mul_one]
      rfl
    have hm : (P.refinementLeviProjection Q z : P.zeroLeviSubgroup) = ⟨g, hM⟩ :=
      Subtype.ext he
    refine ⟨hM, ?_⟩
    rw [← hm]
    exact ⟨(P.refinementLeviProjection Q z).prop, fun χ hc =>
      hχ (χ.comp (P.refinementLeviProjection Q)) (hc.comp (P.continuous_refinementLeviProjection Q))⟩
  · rintro ⟨hM, hQ, hχ⟩
    let m : Q.leviSubgroup := ⟨⟨g, hM⟩, hQ⟩
    refine ⟨(P.inclusionLeviRefinement Q m).prop, fun χ hc => ?_⟩
    exact hχ (χ.comp (P.inclusionLeviRefinement Q))
      (hc.comp ((continuous_subtype_val.comp continuous_subtype_val).subtype_mk _))

/-- The zero Levi of a refined pair is the zero Levi of the inner pair,
embedded by its underlying element in the ambient group. -/
def refinementZeroLeviEquiv : Q.zeroLeviSubgroup ≃* (P.refinement Q).zeroLeviSubgroup where
  toFun m := ⟨m.val, (P.mem_refinement_zeroLeviSubgroup_iff Q).mpr ⟨m.val.prop, m.prop⟩⟩
  invFun m := ⟨⟨m, ((P.mem_refinement_zeroLeviSubgroup_iff Q).mp m.prop).choose⟩,
    ((P.mem_refinement_zeroLeviSubgroup_iff Q).mp m.prop).choose_spec⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_mul' _ _ := rfl

@[simp] theorem coe_refinementZeroLeviEquiv (m : Q.zeroLeviSubgroup) :
    (P.refinementZeroLeviEquiv Q m : G) = (m.val : G) :=
  rfl

end ParabolicPair

end Langlands.RealReductive
