import Langlands.Endoscopy.Weighted.LocalModelTwist
import Langlands.GroupScheme.Reductive.PinningFieldBaseChange
import Langlands.GroupScheme.Reductive.TorusTransportPinning
import Langlands.GroupScheme.Torus.MaximalTransport

/-! # Split root data carried through a field chart -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.LocalModel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Nonstandard
open scoped CategoryTheory.MonObj
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
set_option maxRecDepth 10000

variable {k L : Type u} [Field k] [Field L]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (p : SplitPinning G) {D : BasedDatum.{u,u,u}} (z : p.rootDatum.Equiv D.datum)
    (b : Spec (CommRingCat.of L) ⟶ Spec (CommRingCat.of k))
    {T : CommGroupScheme (Spec (CommRingCat.of L))}
    {H : GroupScheme (Spec (CommRingCat.of L))} [IsAffineHom H.X.hom]
    (t : (CommGroupScheme.baseChange b).obj p.torus ≅ T)
    (g : (GroupScheme.baseChange b).obj G ≅ H) (i : T.toGrp ⟶ H)
    (h : (GroupScheme.baseChange b).map p.inclusion ≫ g.hom = CommGroupScheme.groupHom t.hom ≫ i)

private theorem original_pairing (a : p.rootIndex) (x : D.X) :
    p.rootDatum.toLinearMap (z.weightEquiv.symm x) (p.rootDatum.coroot a) =
      D.datum.toLinearMap x (D.datum.coroot (z.indexEquiv a)) := by
  have he := LinearMap.congr_fun (z.toHom.weight_coweight_transpose_apply _ _
    (D.datum.coroot (z.indexEquiv a))) (z.weightEquiv.symm x)
  rw [z.toHom.coroot_coweightMap_apply, Equiv.symm_apply_apply] at he
  change D.datum.toLinearMap (z.weightEquiv (z.weightEquiv.symm x)) _ = _ at he
  rw [LinearEquiv.apply_symm_apply] at he
  exact he.symm

local instance affineBaseChangeField : IsAffineHom ((GroupScheme.baseChange b).obj G).X.hom := by
  change IsAffineHom (Limits.pullback.snd G.X.hom b)
  infer_instance

include h in
/-- A chart identifying the inclusion with that of a split pinning gives the actual
root datum and the precise weight map from the abstract lattice. -/
theorem field_chart (z : p.rootDatum.Equiv D.datum) :
    IsSplitTorus T.toGrp ∧ IsMaximalTorus i ∧
    ∃ (R : RootDatum p.rootIndex (characterLattice T) (cocharacterLattice T)),
      IsRootDatumOf i R ∧ R.IsReduced ∧ ∃ w : D.X ≃ₗ[ℤ] characterLattice T,
      (∀ a, w (D.datum.root (z.indexEquiv a)) = R.root a) ∧
      (∀ a x, R.toLinearMap (w x) (R.coroot a) =
        D.datum.toLinearMap x (D.datum.coroot (z.indexEquiv a))) ∧
      ∀ x, w x = t.inv ≫ characterLattice.baseChange b p.torus (z.weightEquiv.symm x) := by
  obtain ⟨m, rfl⟩ := Spec.map_surjective b
  let _ : Algebra k L := m.hom.toAlgebra
  let b := algebraBaseMap k L
  let T₀ := (CommGroupScheme.baseChange b).obj p.torus
  let i₀ : T₀.toGrp ⟶ (GroupScheme.baseChange b).obj G := (GroupScheme.baseChange b).map p.inclusion
  let R₀ := SplitRootDatum.baseChange b p.torus p.isSplitTorus p.rootDatum
  have hm : IsMaximalTorus i₀ := (p.baseChangeField (K := L)).isMaximalTorus
  have hs : IsSplitTorus T₀.toGrp := p.isSplitTorus.baseChange b
  have hr : IsRootDatumOf i₀ R₀ := (p.baseChangeField (K := L)).isRootDatum
  have : R₀.IsReduced := (p.baseChangeField (K := L)).isReduced
  let e : T₀.toGrp ≅ T.toGrp := ⟨CommGroupScheme.groupHom t.hom, CommGroupScheme.groupHom t.inv,
    congrArg Additive.toMul t.hom_inv_id, congrArg Additive.toMul t.inv_hom_id⟩
  have hm' : IsMaximalTorus i := (IsMaximalTorus.iso_comp_iff e i).mp (h ▸ hm.comp_iso g)
  let R := torusTransportRootDatum t R₀
  let w₀ : characterLattice p.torus ≃ₗ[ℤ] characterLattice T₀ :=
    (characterLattice.baseChangeEquiv b p.torus p.isSplitTorus).toIntLinearEquiv
  let w₁ : characterLattice T₀ ≃ₗ[ℤ] characterLattice T :=
    (characterLattice.congr t).toIntLinearEquiv
  let w : D.X ≃ₗ[ℤ] characterLattice T := (z.weightEquiv.symm.trans w₀).trans w₁
  refine ⟨IsSplitTorus.of_iso e.symm hs, hm', R, hr.torusTransport t g h,
    torusTransportRootDatum_isReduced t R₀, w, ?_, ?_, fun _ => rfl⟩
  · intro a
    have hz : z.weightEquiv.symm (D.datum.root (z.indexEquiv a)) = p.rootDatum.root a :=
      z.weightEquiv.symm_apply_eq.mpr (z.toHom.root_weightMap_apply _ _ a).symm
    change characterLattice.congr t (characterLattice.baseChange b p.torus
      (z.weightEquiv.symm _)) = _
    rw [hz]
    rfl
  · intro a x
    exact (torusTransportRootDatum_pairing t R₀
      (characterLattice.baseChange b p.torus (z.weightEquiv.symm x)) (R₀.coroot a)).trans
        ((SplitRootDatum.baseChange_pairing b p.torus p.isSplitTorus p.rootDatum
          (z.weightEquiv.symm x) (p.rootDatum.coroot a)).trans (original_pairing p z a x))

end Langlands.Endoscopy.Weighted.LocalModel
