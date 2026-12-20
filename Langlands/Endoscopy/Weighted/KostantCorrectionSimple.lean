import Langlands.Endoscopy.Weighted.KostantCorrectionElimination
import Langlands.Endoscopy.Weighted.KostantBigCellProof
import Langlands.Endoscopy.Weighted.KostantPinningProof
import Langlands.Ngo.PrincipalRootBracketProof

/-! # The negative simple factor of the normalized transporter -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry Opposite Langlands.GroupScheme Langlands.Ngo
open Langlands.GroupScheme.LocalSplitCell Langlands.GroupScheme.Lie
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Endoscopy.Weighted.KostantTransition

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096
set_option synthInstance.maxHeartbeats 150000

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {p : SplitPinning G} {c : p.base.support → ℤ}
  (r : KostantRootMaps p c) (a : p.base.support) (z : RegularCartan p)

local instance : IsAffineHom (Ga k).X.hom := VectorGroup.isAffineHom_groupScheme (CommRingCat.of k) 1
local notation "K" => CommAlgCat.of k k
local notation "D" => CommAlgCat.of k (DualNumber k)
local notation "L" => Additive (lieKernel G k)

private theorem affinePoint_naturality {A B : CommAlgCat.{u} k}
    (f : A ⟶ B) (t : Fin 1 → A) :
    (algSpec (.of k)).map f.op ≫
        VectorGroup.affinePoint (R := .of k) A t =
      VectorGroup.affinePoint (R := .of k) B (fun i => f.hom (t i)) := by
  unfold VectorGroup.affinePoint
  rw [← Functor.map_comp]
  congr 1
  apply Quiver.Hom.unop_inj
  apply CommAlgCat.hom_ext
  apply MvPolynomial.algHom_ext
  intro i
  simp only [unop_comp, Quiver.Hom.unop_op, CommAlgCat.hom_comp,
    CommAlgCat.hom_ofHom, AlgHom.comp_apply, MvPolynomial.aeval_X]

private theorem fst_one (α : characterLattice p.torus) (ξ : lieKernel p.torus.toGrp k) :
    (Lie.characterValue α ξ.val : DualNumber k).fst = 1 := by
  let y := Lie.targetMap (CommGroupScheme.groupHom α) k ξ
  have hy : Lie.reduction (Gm (Spec (CommRingCat.of k))).toGrp y.val = 1 := y.property
  have h := Gm.affineUnitsEquiv_naturality (CommRingCat.of k)
    (CommAlgCat.ofHom (TrivSqZeroExt.fstHom k k k)) y.val
  change Gm.affineUnitsEquiv _ _ (Lie.reduction (Gm (Spec (CommRingCat.of k))).toGrp y.val) =
    _ at h
  rw [hy, map_one] at h
  exact (congrArg (fun z : kˣ => z.val) h).symm

private theorem conjugate {H : Type*} [Group H] (a b z : H)
    (h : z * (a * b * a⁻¹) = b) : b * a * b⁻¹ = z * a := by
  rw [← mul_assoc, ← mul_assoc, mul_inv_eq_iff_eq_mul] at h
  rw [mul_inv_eq_iff_eq_mul, h]

private theorem parameter :
    TrivSqZeroExt.inr (1 : k) +
      (characterValue (-p.rootDatum.root a) z.ξ.val : DualNumber k) *
        TrivSqZeroExt.inl (z.value a : k)⁻¹ = TrivSqZeroExt.inl (z.value a : k)⁻¹ := by
  have h : (characterValue (-p.rootDatum.root a) z.ξ.val : DualNumber k).snd =
      -(z.value a : k) := by
    rw [← z.tangent]
    change z.x (toralLinear k (-p.rootDatum.root a)) = -z.x (toralLinear k (p.rootDatum.root a))
    rw [toralLinear, TensorProduct.tmul_neg, map_neg, map_neg]
    rfl
  have h1 := fst_one (p := p) (-p.rootDatum.root a) z.ξ
  apply TrivSqZeroExt.ext
  · simp [h1]
  · simp [TrivSqZeroExt.snd_mul, h, mul_comm]

private theorem translate :
    adjoint G k (simpleRootPoint (r.neg a) (z.value a : k)⁻¹) z.vector =
      targetMapLinear (r.neg a) k (gaEpsilon k) + z.vector := by
  apply Additive.toMul.injective
  apply Subtype.ext
  let g := simpleRootPoint (r.neg a) (z.value a : k)⁻¹
  let H : AffinePoints G (DualNumber k) := z.ξ.val ≫ p.inclusion.hom.hom
  change constant G g * H * (constant G g)⁻¹ =
    (targetMapLinear (r.neg a) k (gaEpsilon k)).toMul.val * H
  apply conjugate
  have hg : constant G g = VectorGroup.affinePoint (R := .of k) D
      (fun _ : Fin 1 => TrivSqZeroExt.inl (z.value a : k)⁻¹) ≫ (r.neg a).hom.hom := by
    unfold g simpleRootPoint
    rw [constant, affineMap_apply, ← Category.assoc, affinePoint_naturality]
    rfl
  have ht : (targetMapLinear (r.neg a) k (gaEpsilon k)).toMul.val =
      VectorGroup.affinePoint (R := .of k) D (fun _ : Fin 1 => TrivSqZeroExt.inr (1 : k)) ≫
        (r.neg a).hom.hom := by
    rw [VectorGroup.affinePoint_eq_scalarPoint]
    rfl
  unfold H
  rw [hg, (r.neg_weight a).affinePoint_conjugation D z.ξ.val (TrivSqZeroExt.inl (z.value a : k)⁻¹),
    ht, ← MonObj.mul_comp, ← VectorGroup.affinePoint_add]
  congr 2
  funext i
  exact parameter a z

private theorem point_inv (t : k) :
    (simpleRootPoint (r.neg a) t)⁻¹ = simpleRootPoint (r.neg a) (-t) := by
  simp only [simpleRootPoint, VectorGroup.affinePoint_eq_scalarPoint, map_neg]
  exact (rootPoint_neg _ _ _).symm

private theorem shifted_other (b : p.base.support) (hb : b ≠ a) (s : k) :
    adjoint G k (simpleRootPoint (r.neg a) s) (targetMapLinear (r.neg b) k (gaEpsilon k)) ∈
      errors a 0 := by
  let := p.isConnectedReductive.smooth
  have h := LinkedRoots.tangent_mem (r.neg_weight b)
  have hd := simple_depth b
  have hw := wall_other a b hb
  have h0 : targetMapLinear (r.neg b) k (gaEpsilon k) ∈ errors a 0 :=
    space_le_errors a (by simpa using hd) hw h
  have hshift := KostantRootAction.shifted p (finiteCoordinates G) _ _ (r.neg_weight a) s _ _ h
  have hs : (⨆ m : ℕ, weightSpace p.inclusion
      (-p.rootDatum.root b + (m + 1) • (-p.rootDatum.root a))) ≤ errors a 0 := by
    refine iSup_le fun m => space_le_errors a ?_ ?_
    · rw [Nat.cast_zero, map_add, map_nsmul]
      exact add_pos hd (nsmul_pos (simple_depth a) (Nat.succ_ne_zero m))
    · rw [map_add, map_nsmul, wall_zero, smul_zero, add_zero]
      exact hw
  have h1 := add_mem (hs hshift) h0
  rw [sub_add_cancel] at h1
  exact h1

private theorem split_minus (hf : ∑ b : p.base.support,
    targetMapLinear (r.neg b) k (gaEpsilon k) = principalMinus p) :
    ∃ e ∈ errors a 0, adjoint G k (simpleRootPoint (r.neg a) (z.value a : k)⁻¹)
      (z.vector + e) = z.vector + principalMinus p := by
  let g := simpleRootPoint (r.neg a) (z.value a : k)⁻¹
  let y : L := ∑ b ∈ Finset.univ.erase a, targetMapLinear (r.neg b) k (gaEpsilon k)
  refine ⟨adjoint G k g⁻¹ y, ?_, ?_⟩
  · unfold g y
    rw [point_inv, map_sum]
    exact Submodule.sum_mem _ fun b hb => shifted_other r a b (Finset.mem_erase.mp hb).1 _
  · have he : principalMinus p = targetMapLinear (r.neg a) k (gaEpsilon k) + y := by
      rw [← hf]
      exact (Finset.add_sum_erase _ _ (Finset.mem_univ a)).symm
    unfold g
    rw [map_add, translate, ← Module.End.mul_apply, ← map_mul, mul_inv_cancel, map_one,
      Module.End.one_apply, he]
    abel

theorem lower_factor (hc : GoodCharacteristic k p.base) (hf : ∑ b : p.base.support,
    targetMapLinear (r.neg b) k (gaEpsilon k) = principalMinus p) :
    ∃ v ∈ common p ((cartanCoroot p a (z.value a) ≫ p.inclusion.hom.hom) * r.simpleLift a),
      adjoint G k (simpleRootPoint (r.neg a) (z.value a : k)⁻¹ * v) z.vector =
        z.vector + principalMinus p := by
  obtain ⟨e, he, eq⟩ := split_minus r a z hf
  obtain ⟨v, hv, hv'⟩ := lift_errors r a z hc e he
  exact ⟨v, hv, by rw [map_mul, Module.End.mul_apply, hv', eq]⟩

/-- Right multiplication by the corrected simple representative preserves
normalization and changes the source by the simple reflection. -/
theorem simple_step (hc : GoodCharacteristic k p.base) (hpr : IsPrincipalExpansion p c)
    (a : p.base.support) (z : RegularCartan p) (Y : Additive (lieKernel G k))
    (hY : IsKostantValue p z.vector Y) (C : Lie.AffinePoints G k)
    (hC : IsNormalizedKostantLift p z.vector Y C) :
    ∃ z' : RegularCartan p,
      z'.x = z.x.comp (toralAction k p.rootDatum (RootPairing.weylGroup.ofIdx p.rootDatum a)) ∧
      IsNormalizedKostantLift p z'.vector Y
        (C * ((cartanCoroot p a (z.value a) ≫ p.inclusion.hom.hom) * r.simpleLift a)) := by
  obtain ⟨z', he, hz⟩ := simple_translate r hc a z
  refine ⟨z', he, by rw [map_mul, Module.End.mul_apply, hz, hC.1], ?_⟩
  obtain ⟨⟨u, hu, hu'⟩, hunique⟩ := (kostantBigCell k G p hc z).2 Y hY
  obtain ⟨v, hv, hv'⟩ := lower_factor r a z hc (r.sum_neg hpr hc)
  let t := z.value a
  let m := (cartanCoroot p a t ≫ p.inclusion.hom.hom) * r.simpleLift a
  have hnorm : IsNormalizedKostantLift p z.vector Y
      (u * (simpleRootPoint (r.neg a) (t : k)⁻¹ * v)) := by
    refine ⟨?_, u, hu, _, (kostantUMinus p).mul_mem (negative_point r a _) (mem_common.mp hv).1, rfl⟩
    rw [map_mul, Module.End.mul_apply, hv', hu']
  refine ⟨u * simpleRootPoint (r.pos a) t, (kostantUPlus p).mul_mem hu (positive_point r a _),
    simpleRootPoint (r.neg a) (-(t : k)⁻¹) * (m⁻¹ * v * m),
    (kostantUMinus p).mul_mem (negative_point r a _) (mem_common.mp hv).2, ?_⟩
  calc
    C * m = u * (simpleRootPoint (r.neg a) (t : k)⁻¹ * m) * (m⁻¹ * v * m) := by
      rw [hunique.unique hC hnorm]
      group
    _ = _ := by
      rw [simple_factor r a hc t]
      simp only [mul_assoc]

end Langlands.Endoscopy.Weighted.KostantTransition
