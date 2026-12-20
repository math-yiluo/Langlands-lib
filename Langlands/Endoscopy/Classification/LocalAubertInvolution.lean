import Langlands.Endoscopy.Classification.LocalAubertOperators

/-! # Characterization and involutivity of the connected dual on packet labels -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Packet _root_.CategoryTheory SmoothRep Aubert.General Aubert.General.RationalPointFamily
open SmoothRep.FiniteLengthGrothendieckGroup
open scoped Classical CategoryTheory.MonObj
universe u v w i g r o a
variable {k : Type a} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]

namespace LocalGroup.RationalChart
variable (D : RationalChart k) {L : LocalGroup.{g}} (e : D.X ≃ₜ* L.X)
    (hc : ∀ x, x ∈ L.identity) (π σ : L.Irr.{g,max (a+1) r})

/-- The rational cuspidal series condition on the pullback of the chosen representative. -/
def PointSeries (I : Finset D.Roots) (π : L.Irr.{g,max (a+1) r}) : Prop :=
  let C := D.system.{a,r} (D.pointMeasure e)
  IsInCuspidalSeries.{a,a,max (a+1) r} C.P C.M C.U C.h C.closed I (C.hM I) (C.hL I)
    (SmoothRep.pullback e (L.model π))

theorem pointSeries_support :
    D.PointSeries e ((D.system.{a,r} (D.pointMeasure e)).support ((D.change e hc).label π)) π := by
  let C := D.system.{a,r} (D.pointMeasure e)
  let τ := (D.change e hc).label π
  obtain ⟨_, ρ, hρ, hcusp, S, T, ⟨h⟩⟩ :=
    (C.series _ τ.val.exists_eq.choose_spec.choose).choose_spec
  obtain ⟨j⟩ := (D.change e hc).model_label π
  exact ⟨(isIrreducible_comp_continuousMulEquiv_iff _ e).mpr
    π.val.exists_eq.choose_spec.choose, ρ, hρ, hcusp, S, T, ⟨j.symm ≪≫ h⟩⟩

omit [ValuativeRel k] [IsNonarchimedeanLocalField k] in
private theorem pointClass_separates
    (h : D.pointClass e π = D.pointClass e σ ∨ D.pointClass e π = -D.pointClass e σ) :
    π = σ := by
  have hi (τ : L.Irr.{g,max (a+1) r}) : (SmoothRep.pullback e (L.model τ)).IsIrreducible :=
    (isIrreducible_comp_continuousMulEquiv_iff _ e).mpr τ.val.exists_eq.choose_spec.choose
  have hl (τ : L.Irr.{g,max (a+1) r}) := hasFiniteLength_of_isIrreducible (hi τ)
  rcases h with h | h
  · obtain ⟨i⟩ := (ofRepresentation_eq_irreducible_iff _ _ (hl π) (hi σ) (hl σ)).mp h
    let j := (pullbackSymmIso e (L.model π)).symm ≪≫
      (pullbackFunctor e.symm).mapIso (SmoothRep.mkIso i) ≪≫ pullbackSymmIso e (L.model σ)
    exact Subtype.ext (π.val.exists_eq.choose_spec.choose_spec.symm.trans
      (((irreducibleIsoClass_eq_iff π.val.exists_eq.choose_spec.choose
        σ.val.exists_eq.choose_spec.choose).mpr ⟨j⟩).trans σ.val.exists_eq.choose_spec.choose_spec))
  · exact (ofRepresentation_ne_neg_irreducible _ _ (hl π) (hi σ) (hl σ) h).elim

/-- The unadjusted exact class identity at any actual support characterizes the dual. -/
theorem atGroup_dual_iff :
    (D.atGroup e hc).dual π = σ ↔
      ∃ I, D.PointSeries e I π ∧
        canonicalRationalAlternatingOperator.{a,r} D.reductive D.i D.ν D.maximal D.generic
          dynamicInductionFiniteLength dynamicJacquetFiniteLength (D.pointClass e π) =
            (-1 : ℤ)^I.card • D.pointClass e σ := by
  constructor
  · rintro rfl
    exact ⟨_, D.pointSeries_support e hc π, D.atGroup_class e hc π⟩
  · rintro ⟨I, _, h⟩
    rw [D.atGroup_class e hc π] at h
    apply D.pointClass_separates e
    rcases neg_one_pow_eq_or ℤ
        ((D.system.{a,r} (D.pointMeasure e)).support ((D.change e hc).label π)).card with hm | hm <;>
      rcases neg_one_pow_eq_or ℤ I.card with hn | hn <;> simp [hm, hn] at h
    · exact Or.inl h
    · exact Or.inr h
    · exact Or.inr (neg_eq_iff_eq_neg.mp h)
    · exact Or.inl h

theorem atGroup_involutive : Function.Involutive (D.atGroup.{g,r,a} e hc).dual := by
  intro π
  let A := canonicalRationalAlternatingOperator.{a,r} D.reductive D.i D.ν D.maximal D.generic
    dynamicInductionFiniteLength dynamicJacquetFiniteLength
  have h : A (A (D.pointClass e π)) = D.pointClass e π :=
    LinearMap.congr_fun (D.system.{a,r} (D.pointMeasure e)).involutive _
  unfold A at h
  rw [D.atGroup_class e hc π, map_smul, D.atGroup_class e hc, smul_smul, ← pow_add] at h
  apply D.pointClass_separates e
  let I (τ : L.Irr.{g,max (a+1) r}) :=
    (D.system.{a,r} (D.pointMeasure e)).support ((D.change e hc).label τ)
  rcases neg_one_pow_eq_or ℤ ((I π).card + (I ((D.atGroup e hc).dual π)).card) with hp | hp
  · rw [hp, one_smul] at h
    exact Or.inl h
  · rw [hp, neg_smul, one_smul] at h
    exact Or.inr (neg_eq_iff_eq_neg.mp h)

end LocalGroup.RationalChart

namespace PacketTable.Operators
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max (a+1) r,o} K} (T : B.Operators k)

theorem dual_involutive (H) (h : B.C.kind H ≠ .evenO) :
    Function.Involutive ((B.duality T.models).dual H) := by
  change Function.Involutive (T.models H).dual
  rw [models, dite_eq_right h]
  exact (T.chart H h).atGroup_involutive _ _

theorem dual_surjective (H) (h : B.C.kind H ≠ .evenO) :
    Function.Surjective ((B.duality T.models).dual H) :=
  (T.dual_involutive H h).surjective

end PacketTable.Operators
end Langlands.Endoscopy.Classification
