import Langlands.GroupScheme.SplitExistence.ToChevalleyData

/-! # Restricting the universe of a Chevalley representation -/

noncomputable section

universe u v

open Matrix

namespace Langlands.GroupScheme.SplitExistence.ChevalleyLieData

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000

section Coefficients

variable {R : Type u} [CommRing R]

private abbrev rise (R : Type u) [CommRing R] : R →+* ULift.{v} R :=
  ULift.ringEquiv.symm.toRingHom

private abbrev dropCoeff (R : Type u) [CommRing R] : ULift.{v} R →+* R :=
  ULift.ringEquiv.toRingHom

private theorem upper_rise (s : R) :
    (sl2Upper s).map (rise.{u,v} R) = sl2Upper (rise.{u,v} R s) := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem lower_rise (s : R) :
    (sl2Lower s).map (rise.{u,v} R) = sl2Lower (rise.{u,v} R s) := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem diag_rise (t : Rˣ) :
    (sl2Diag t).map (rise.{u,v} R) = sl2Diag (Units.map (rise.{u,v} R).toMonoidHom t) := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem weyl_rise (R : Type u) [CommRing R] :
    sl2Weyl.map (rise.{u,v} R) = sl2Weyl := by
  apply Subtype.ext
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

end Coefficients

variable {J X Y : Type u} [AddCommGroup X] [AddCommGroup Y]
  {J' X' Y' : Type (max u v)} [AddCommGroup X'] [AddCommGroup Y']
  {P : RootDatum J X Y} {Q : RootDatum J' X' Y'} {b : P.Base} {c : Q.Base}
  (D : ChevalleyLieData Q c) (e : RootPairing.Equiv P Q)
  (hb : ∀ j, j ∈ b.support ↔ e.indexEquiv j ∈ c.support)

private theorem root_image (j : J) : e.weightEquiv (P.root j) = Q.root (e.indexEquiv j) :=
  RootPairing.Hom.root_weightMap_apply P Q j e.toHom

private theorem root_preimage (j : J') : P.root (e.indexEquiv.symm j) =
    e.weightEquiv.symm (Q.root j) := by
  rw [LinearEquiv.eq_symm_apply, root_image, Equiv.apply_symm_apply]

private theorem reflection_image (i j : J) : e.indexEquiv (P.reflectionPerm i j) =
    Q.reflectionPerm (e.indexEquiv i) (e.indexEquiv j) := by
  apply Q.root.injective
  rw [← root_image, RootPairing.root_reflectionPerm, RootPairing.Equiv.weightEquiv_reflection,
    root_image, RootPairing.root_reflectionPerm]

private theorem pairing_image (x : X') (i : J) :
    P.toLinearMap (e.weightEquiv.symm x) (P.coroot i) =
      Q.toLinearMap x (Q.coroot (e.indexEquiv i)) := by
  rw [← e.weightEquiv.apply_symm_apply x, RootPairing.Equiv.toLinearMap_weightEquiv,
    RootPairing.Equiv.coweightEquiv_apply, RootPairing.Hom.coroot_coweightMap_apply,
    Equiv.symm_apply_apply, LinearEquiv.symm_apply_apply]

private def simpleImage (i : b.support) : c.support :=
  ⟨e.indexEquiv i, (hb i).mp i.property⟩

/-- Pull an integral Chevalley representation back to an equivalent based root datum
in a smaller universe. The rank-one representations act through lifted coefficients. -/
def restrictAlong : ChevalleyLieData P b where
  ℓ := D.ℓ.comp e.weightEquiv.toAddEquiv.toAddMonoidHom
  ℓ_pos i hi := by
    change 0 < D.ℓ (e.weightEquiv (P.root i))
    rw [root_image]
    exact D.ℓ_pos _ ((hb i).mp hi)
  n := D.n
  wt a := e.weightEquiv.symm (D.wt a)
  closure_range_wt := by
    let f := e.weightEquiv.symm.toAddEquiv.toAddMonoidHom
    change AddSubgroup.closure (Set.range (f ∘ D.wt)) = ⊤
    rw [Set.range_comp, ← AddMonoidHom.map_closure, D.closure_range_wt]
    exact AddSubgroup.map_top_of_surjective _ e.weightEquiv.symm.surjective
  e j := D.e (e.indexEquiv j)
  e_zero j := D.e_zero _
  e_mul j := D.e_mul _
  e_eq_zero j := D.e_eq_zero _
  e_weight j m a d h := by
    rw [D.e_weight _ m a d h, map_add, map_nsmul, ← root_image, LinearEquiv.symm_apply_apply]
  e_one_map_ne_zero j := D.e_one_map_ne_zero _
  φ i R _ := (GeneralLinearGroup.map (dropCoeff.{u,v} R)).comp
    ((D.φ (simpleImage e hb i) (ULift.{v} R)).comp (SpecialLinearGroup.map (rise.{u,v} R)))
  φ_natural i R S _ _ f g := by
    exact congrArg (fun A => A.map (dropCoeff.{u,v} S))
      (D.φ_natural (simpleImage e hb i) (ULift.{v} R) (ULift.{v} S) f.ulift
        (g.map (rise.{u,v} R)))
  φ_upper i R _ s := by
    change (D.φ (simpleImage e hb i) _ ((sl2Upper s).map (rise.{u,v} R))).val.map
      (dropCoeff.{u,v} R) = _
    rw [upper_rise, D.φ_upper, divExp_map]
    rfl
  φ_lower i R _ s := by
    change (D.φ (simpleImage e hb i) _ ((sl2Lower s).map (rise.{u,v} R))).val.map
      (dropCoeff.{u,v} R) = _
    rw [lower_rise, D.φ_lower, divExp_map, reflection_image]
    rfl
  φ_diag i R _ t := by
    change (D.φ (simpleImage e hb i) _ ((sl2Diag t).map (rise.{u,v} R))).val.map
      (dropCoeff.{u,v} R) = _
    rw [diag_rise, D.φ_diag, diagonal_map (map_zero _)]
    apply congrArg diagonal
    funext a
    rw [pairing_image, ← map_zpow]
    rfl
  weyl_weight i R _ a d h := by
    change (D.φ (simpleImage e hb i) _ (sl2Weyl.map (rise.{u,v} R))).val.map
      (dropCoeff.{u,v} R) a d ≠ 0 at h
    rw [weyl_rise] at h
    apply e.weightEquiv.injective
    rw [RootPairing.Equiv.weightEquiv_reflection, LinearEquiv.apply_symm_apply,
      LinearEquiv.apply_symm_apply]
    apply D.weyl_weight (simpleImage e hb i) (ULift.{v} R)
    intro hz
    exact h (by rw [Matrix.map_apply, hz, map_zero])
  weyl_conj i j := by
    obtain ⟨ε, hε, h⟩ := D.weyl_conj (simpleImage e hb i) (e.indexEquiv j)
    refine ⟨ε, hε, fun R _ s => ?_⟩
    have ht := congrArg (fun A => A.map (dropCoeff.{u,v} R))
      (h (ULift.{v} R) (rise.{u,v} R s))
    simp only [Matrix.map_mul, divExp_map, map_mul, map_intCast] at ht
    simp only [MonoidHom.comp_apply, weyl_rise]
    rw [reflection_image e i.val j]
    exact ht
  lie_e_e j l h := by
    have h' : Q.root (e.indexEquiv l) ≠ -Q.root (e.indexEquiv j) := by
      rw [← root_image, ← root_image, ← map_neg]
      exact e.weightEquiv.injective.ne h
    rcases D.lie_e_e _ _ h' with hz | ⟨k, n, hk, hn⟩
    · exact Or.inl hz
    refine Or.inr ⟨e.indexEquiv.symm k, n, ?_, ?_⟩
    · rw [root_preimage, hk, map_add, ← root_image, ← root_image,
        LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply]
    · rw [Equiv.apply_symm_apply]
      exact hn

theorem restrictAlong_n : (D.restrictAlong e hb).n = D.n := rfl

theorem restrictAlong_wt (a : Fin D.n) :
    (D.restrictAlong e hb).wt a = e.weightEquiv.symm (D.wt a) := rfl

theorem restrictAlong_e (j : J) :
    (D.restrictAlong e hb).e j = D.e (e.indexEquiv j) := rfl

variable [Finite J]

theorem restrictAlong_toChevalleyData_n :
    (D.restrictAlong e hb).toChevalleyData.n = D.n := rfl

theorem restrictAlong_toChevalleyData_wt (a : Fin D.n) :
    (D.restrictAlong e hb).toChevalleyData.wt a = e.weightEquiv.symm (D.wt a) := rfl

theorem restrictAlong_toChevalleyData_e (j : J) :
    (D.restrictAlong e hb).toChevalleyData.e j = D.e (e.indexEquiv j) := rfl

end Langlands.GroupScheme.SplitExistence.ChevalleyLieData
