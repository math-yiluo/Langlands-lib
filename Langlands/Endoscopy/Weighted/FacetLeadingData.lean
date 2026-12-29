import Langlands.Endoscopy.Weighted.PinnedWordSignGroup
import Langlands.Endoscopy.Weighted.FacetSplitWordModel

/-! # Common integral simple-root operators for two pinned groups -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.Facet.Leading

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Ngo Nonstandard
open GroupScheme.SplitExistence Matrix
open scoped CategoryTheory.MonObj Classical

universe u v i x y
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 100000

section Relabel

variable {J X Y : Type u} [AddCommGroup X] [AddCommGroup Y]
  {P : RootDatum J X Y} {b : P.Base}
  {J' X' Y' : Type (max u v)} [AddCommGroup X'] [AddCommGroup Y']
  {P' : RootDatum J' X' Y'} {b' : P'.Base}

private def up (R : Type u) [CommRing R] : R →+* ULift.{v} R :=
  ULift.ringEquiv.symm.toRingHom

private def down (R : Type u) [CommRing R] : ULift.{v} R →+* R :=
  ULift.ringEquiv.toRingHom

variable (S : SimpleRootData P' b') (e : X' ≃ₗ[ℤ] X) (β : b.support ≃ b'.support)
  (hr : ∀ a : b.support, e (P'.root (β a)) = P.root a)
  (hc : ∀ (a : b.support) (x : X'),
    P.toLinearMap (e x) (P.coroot a) = P'.toLinearMap x (P'.coroot (β a)))

/-- Relabel the weights and simple indices of integral data. The homomorphism on
`SL₂(R)` is evaluated over the isomorphic ring in the larger universe. -/
def relabel : SimpleRootData P b where
  ℓ := S.ℓ.comp e.symm.toAddEquiv.toAddMonoidHom
  ℓ_pos i hi := by
    change 0 < S.ℓ (e.symm (P.root i))
    rw [← hr ⟨i, hi⟩, LinearEquiv.symm_apply_apply]
    exact S.ℓ_pos _ (β ⟨i, hi⟩).property
  n := S.n
  wt j := e (S.wt j)
  closure_range_wt := by
    have h : Set.range (fun j => e (S.wt j)) =
        (e.toAddEquiv.toAddMonoidHom : X' →+ X) '' Set.range S.wt := by rw [← Set.range_comp]; rfl
    rw [h, ← AddMonoidHom.map_closure, S.closure_range_wt]
    exact AddSubgroup.map_top_of_surjective _ e.surjective
  E a := S.E (β a)
  F a := S.F (β a)
  E_zero a := S.E_zero _
  F_zero a := S.F_zero _
  E_mul a := S.E_mul _
  F_mul a := S.F_mul _
  E_eq_zero a := S.E_eq_zero _
  F_eq_zero a := S.F_eq_zero _
  E_weight a k c d h := by rw [S.E_weight _ _ _ _ h, map_add, map_nsmul, hr]
  F_weight a k c d h := by rw [← S.F_weight _ _ _ _ h, map_add, map_nsmul, hr]
  E_one_map_ne_zero a := S.E_one_map_ne_zero _
  F_one_map_ne_zero a := S.F_one_map_ne_zero _
  φ a R _ := (GeneralLinearGroup.map (down.{u,v} R)).comp
    ((S.φ (β a) (ULift.{v} R)).comp (SpecialLinearGroup.map (up.{u,v} R)))
  φ_natural a R T _ _ f g := by
    let h : ULift.{v} R →+* ULift.{v} T := (up T).comp (f.comp (down R))
    have eq : ((g.map (up R)).map h) = (g.map f).map (up T) := rfl
    have H := S.φ_natural (β a) _ _ h (g.map (up R))
    rw [eq] at H
    exact congrArg (fun M => M.map (down T)) H
  φ_upper a R _ s := by
    have h : (sl2Upper s).map (up.{u,v} R) = sl2Upper (up R s) := by
      apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> rfl
    change (S.φ (β a) _ ((sl2Upper s).map (up R))).val.map (down R) = _
    rw [h, S.φ_upper, divExp_map]; rfl
  φ_lower a R _ s := by
    have h : (sl2Lower s).map (up.{u,v} R) = sl2Lower (up R s) := by
      apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> rfl
    change (S.φ (β a) _ ((sl2Lower s).map (up R))).val.map (down R) = _
    rw [h, S.φ_lower, divExp_map]; rfl
  φ_diag a R _ s := by
    have h : (sl2Diag s).map (up.{u,v} R) =
        sl2Diag (Units.map (up.{u,v} R).toMonoidHom s) := by
      apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> rfl
    change (S.φ (β a) _ ((sl2Diag s).map (up R))).val.map (down R) = _
    rw [h, S.φ_diag, Matrix.diagonal_map (map_zero _)]
    congr 1
    funext c
    rw [hc, ← map_zpow]
    rfl
  weyl_weight a R _ c d h := by
    have hw : (sl2Weyl (R := R)).map (up.{u,v} R) = sl2Weyl := by
      apply Subtype.ext; ext i j; fin_cases i <;> fin_cases j <;> rfl
    change (down R) ((S.φ (β a) _ (sl2Weyl.map (up R))).val c d) ≠ 0 at h
    rw [hw] at h
    rw [S.weyl_weight _ _ _ _ (fun h0 => h (h0 ▸ map_zero _)), RootPairing.reflection_apply,
      RootPairing.reflection_apply, map_sub, map_zsmul, hr]
    exact congrArg (fun n : ℤ => e (S.wt d) - n • P.root a) (hc a (S.wt d)).symm
  E_F_same a := by rw [S.E_F_same]; simp only [hc]
  E_F_comm a a' ha := S.E_F_comm _ _ (β.injective.ne ha)

/-- Both ordered products, including the product for the inverse, remain unchanged. -/
theorem relabel_word {α : Type*} (l : List α) (f : α → b.support) (g : α → b'.support)
    (h : ∀ a, β (f a) = g a) :
    (relabel S e β hr hc).wordMat (l.map f) = S.wordMat (l.map g) ∧
    (relabel S e β hr hc).wordMatInv (l.map f) = S.wordMatInv (l.map g) := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons a l ih =>
    simp only [List.map_cons, SimpleRootData.wordMat, SimpleRootData.wordMatInv, ih.1, ih.2,
      ← h a]
    exact ⟨rfl, rfl⟩

end Relabel

section Pinnings

variable {D : BasedDatum.{i,x,y}} {W : Set D.I} {w : Words W}
  {K : Type u} [Field K] {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]
  {p : SplitPinning G}

/-- Conjugate the chosen simple operator by the prescribed integral Weyl product. -/
def wordMatrix (T : SimpleRootData p.rootDatum p.base) (b : w.base ≃ p.base.support)
    (a : W) : Matrix (Fin T.n) (Fin T.n) ℤ :=
  T.wordMat ((w.word a).map b) * T.E (b (w.start a)) 1 * T.wordMatInv ((w.word a).map b)

variable {K' : Type (max u v)} [Field K'] {G' : GroupScheme (Spec (CommRingCat.of K'))}
  [IsAffineHom G'.X.hom] {p' : SplitPinning G'}
  (T : SimpleRootData p'.rootDatum p'.base)
  (L : LeviCoordinates p D W) (b : w.base ≃ p.base.support)
  (hb : ∀ j, L.index (b j).val = j.val)
  (L' : LeviCoordinates p' D W) (b' : w.base ≃ p'.base.support)
  (hb' : ∀ j, L'.index (b' j).val = j.val)

include hb hb' in
private theorem agree_index (a : p.base.support) :
    L'.index ((b.symm.trans b') a).val = L.index a.val := by
  change L'.index (b' (b.symm a)).val = _
  rw [hb', ← hb (b.symm a), Equiv.apply_symm_apply]

include hb hb' in
private theorem agree_root (a : p.base.support) :
    (L'.weight.symm.trans L.weight) (p'.rootDatum.root ((b.symm.trans b') a)) =
      p.rootDatum.root a := by
  rw [← L'.root, LinearEquiv.trans_apply, LinearEquiv.symm_apply_apply,
    agree_index L b hb L' b' hb', L.root]

include hb hb' in
private theorem agree_pairing (a : p.base.support) (χ : characterLattice p'.torus) :
    p.rootDatum.toLinearMap ((L'.weight.symm.trans L.weight) χ) (p.rootDatum.coroot a) =
      p'.rootDatum.toLinearMap χ (p'.rootDatum.coroot ((b.symm.trans b') a)) := by
  rw [LinearEquiv.trans_apply, L.pairing, ← agree_index L b hb L' b' hb' a,
    ← L'.pairing, LinearEquiv.apply_symm_apply]

/-- Read the integral data of the common model in the coordinates of `p`. -/
def dataFor : SimpleRootData p.rootDatum p.base :=
  relabel T (L'.weight.symm.trans L.weight) (b.symm.trans b')
    (agree_root L b hb L' b' hb') (agree_pairing L b hb L' b' hb')

theorem dataFor_weight (c : Fin T.n) :
    L.weight.symm ((dataFor T L b hb L' b' hb').wt c) = L'.weight.symm (T.wt c) :=
  L.weight.symm_apply_apply _

theorem dataFor_word (a : W) :
    wordMatrix (dataFor T L b hb L' b' hb') b a = wordMatrix T b' a := by
  have h (j : w.base) : (b.symm.trans b') (b j) = b' j :=
    congrArg b' (b.symm_apply_apply j)
  obtain ⟨h₁, h₂⟩ := relabel_word T (L'.weight.symm.trans L.weight) (b.symm.trans b')
    (agree_root L b hb L' b' hb') (agree_pairing L b hb L' b' hb') (w.word a) b b' h
  have h₃ : (dataFor T L b hb L' b' hb').E (b (w.start a)) 1 = T.E (b' (w.start a)) 1 :=
    congrArg (fun j => T.E j 1) (h (w.start a))
  unfold wordMatrix
  rw [h₃]
  unfold dataFor
  rw [h₁, h₂]

end Pinnings
end Langlands.Endoscopy.Weighted.Facet.Leading
