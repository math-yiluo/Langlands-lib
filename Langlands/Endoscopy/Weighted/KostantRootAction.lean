import Langlands.Endoscopy.Weighted.KostantBigCell
import Langlands.Ngo.PrincipalHeightProof
import Langlands.GroupScheme.Reductive.PinnedRigidityReduction
import Langlands.GroupScheme.Lie.AffineBracketAdjoint
import Langlands.GroupScheme.Lie.TorusRegularElement
import Langlands.GroupScheme.Absolute.SplitRootSubgroupProof
import Langlands.GroupScheme.Lie.ElementCentralizerRepresentability
import Langlands.GroupScheme.Reductive.AdjointWeightBasis
import Langlands.GroupScheme.MatrixRepresentation.AdditiveInvariantSubspaces

/-! # The first two terms of the adjoint root action -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Opposite Langlands.GroupScheme
open Langlands.Ngo
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

namespace Langlands.Endoscopy.Weighted.KostantRootAction

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] (p : SplitPinning G)

local notation "Ga" => VectorGroup.groupScheme (CommRingCat.of k) 1
local notation "K" => CommAlgCat.of k k
local notation "D" => CommAlgCat.of k (DualNumber k)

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

private theorem fst_zero (t : Fin 1 → DualNumber k)
    (ht : Lie.reduction Ga (VectorGroup.affinePoint (R := .of k) D t) = 1) :
    (t 0).fst = 0 := by
  rw [Lie.reduction, Lie.affineMap_apply, affinePoint_naturality] at ht
  have h := congrArg (Corepresented.affinePointsEquiv (VectorGroup.functor (.of k) 1)
    (VectorGroup.corepresentableBy (.of k) 1) K) ht
  rw [VectorGroup.affinePointsEquiv_affinePoint, map_one] at h
  exact congrArg (fun z : Multiplicative (Fin 1 → k) => z.toAdd 0) h

private theorem weight_iff {d : ℕ} (C : Lie.FiniteCoordinates G d)
    (β : characterLattice p.torus) (v : Additive (lieKernel G k)) :
    v ∈ weightSpace p.inclusion β ↔
      C.equiv K v ∈ p.representationWeightSpace (Lie.adjointRepresentation C) β := by
  rw [p.mem_representationWeightSpace_iff_affine]
  have h (A : CommAlgCat.{u} k) (t : GroupScheme.affinePoints p.torus.toGrp A) :
      adjoint G A (t ≫ p.inclusion.hom.hom) (lieKernelMapLinear G (Algebra.ofId k A) v) =
          (Lie.characterValue β t : A) • lieKernelMapLinear G (Algebra.ofId k A) v ↔
      (Lie.adjointRepresentation C).affineAction A (t ≫ p.inclusion.hom.hom)
          (fun i => algebraMap k A (C.equiv K v i)) =
        (Lie.characterValue β t : A) • (fun i => algebraMap k A (C.equiv K v i)) := by
    have he : C.equiv A (lieKernelMapLinear G (Algebra.ofId k A) v) =
        fun i => algebraMap k A (C.equiv K v i) :=
      C.naturality (CommAlgCat.ofHom (Algebra.ofId k A)) v
    rw [← he, Lie.adjointRepresentation_affineAction, ← LinearEquiv.map_smul,
      (C.equiv A).injective.eq_iff]
  exact ⟨fun hv A t => (h A t).mp (hv A t), fun hv A _ _ t =>
    (h (.of k A) t).mpr (hv (.of k A) t)⟩

open MatrixRepresentation.AdditiveDividedPowers

/-- Subtract the constant and the infinitesimal value from the rational action.
Use one bound for the three evaluations, including over finite fields. -/
private theorem expansion {d : ℕ} (ρ : MatrixRepresentation Ga (Fin d))
    (v : Fin d → k) (c : k) (t : DualNumber k) :
    ∃ N : ℕ, ρ.affineAction K (VectorGroup.affinePoint (R := .of k) K
        (fun _ : Fin 1 => c)) v - v -
      (fun i => (ρ.affineAction D (VectorGroup.affinePoint (R := .of k) D
        (fun _ : Fin 1 => t)) (fun j => algebraMap k (DualNumber k) (v j)) i).snd) =
      ∑ m ∈ Finset.range N, (c ^ m - (0 : k) ^ m - (t ^ m).snd) • dividedPower ρ m v := by
  obtain ⟨N, hN⟩ :=
    MatrixRepresentation.AdditiveInvariantSubspaces.linearFunctional_affineAction_eq_sum ρ v
  have h (b : k) : ρ.affineAction K (VectorGroup.affinePoint (R := .of k) K
      (fun _ : Fin 1 => b)) v =
      ∑ m ∈ Finset.range N, b ^ m • dividedPower ρ m v :=
    hN K b (LinearMap.id : k →ₗ[k] k)
  have h0 := h 0
  rw [show (fun _ : Fin 1 => (0 : k)) = 0 from rfl, VectorGroup.affinePoint_zero,
    map_one] at h0
  refine ⟨N, ?_⟩
  simp only [sub_smul, Finset.sum_sub_distrib, ← h c, ← h0]
  exact congrArg (_ - ·) (hN D t (TrivSqZeroExt.sndHom k k))

local notation "L" => Additive (lieKernel G k)
local notation "X" => characterLattice p.torus

set_option synthInstance.maxHeartbeats 150000 in
private theorem remainder {d : ℕ} (C : Lie.FiniteCoordinates G d)
    (α : X) (x : Ga ⟶ G) (hx : VectorGroup.IsTorusEquivariant p.inclusion x α)
    (c : k) (t : DualNumber k) (r : ℕ)
    (hr : ∀ m : ℕ, m < r → c ^ m - (0 : k) ^ m - (t ^ m).snd = 0)
    (β : X) (v : L) (hv : v ∈ weightSpace p.inclusion β) (w : L)
    (hw : C.equiv K w = fun i => (((Lie.adjointRepresentation C).restrict x).affineAction D
        (VectorGroup.affinePoint (R := .of k) D (fun _ : Fin 1 => t))
        (fun j => algebraMap k (DualNumber k) (C.equiv K v j)) i).snd) :
    adjoint G k (VectorGroup.affinePoint (R := .of k) K (fun _ : Fin 1 => c) ≫ x.hom.hom)
        v - v - w ∈ ⨆ m : ℕ, weightSpace p.inclusion (β + (m + r) • α) := by
  obtain ⟨N, h⟩ := expansion ((Lie.adjointRepresentation C).restrict x) (C.equiv K v) c t
  rw [MatrixRepresentation.affineAction_restrict, Lie.adjointRepresentation_affineAction,
    ← hw, ← map_sub, ← map_sub] at h
  rw [← (C.equiv K).symm_apply_apply (_ - w), h, map_sum]
  apply Submodule.sum_mem
  intro m _
  by_cases hm : m < r
  · simp only [hr m hm, zero_smul, map_zero, zero_mem]
  rw [map_smul]
  apply Submodule.smul_mem
  apply Submodule.mem_iSup_of_mem (m - r)
  rw [Nat.sub_add_cancel (le_of_not_gt hm), weight_iff p C, LinearEquiv.apply_symm_apply]
  exact SplitPinning.dividedPower_mem_representationWeightSpace_of_equivariant
    (p := p) hx (Lie.adjointRepresentation C) m ((weight_iff p C β v).mp hv)

set_option synthInstance.maxHeartbeats 150000 in
/-- Every nonconstant term of an equivariant root action shifts the weight by
at least one copy of the character. -/
theorem shifted {d : ℕ} (C : Lie.FiniteCoordinates G d)
    (α : X) (x : Ga ⟶ G) (hx : VectorGroup.IsTorusEquivariant p.inclusion x α) (c : k)
    (β : X) (v : L) (hv : v ∈ weightSpace p.inclusion β) :
    adjoint G k (VectorGroup.affinePoint (R := .of k) K (fun _ : Fin 1 => c) ≫ x.hom.hom)
        v - v ∈ ⨆ m : ℕ, weightSpace p.inclusion (β + (m + 1) • α) := by
  rw [← sub_zero (_ - v)]
  refine remainder p C α x hx c 0 1 (fun m hm => ?_) β v hv 0 ?_
  · rw [show m = 0 by omega]
    simp
  · rw [show (fun _ : Fin 1 => (0 : DualNumber k)) = 0 from rfl,
      VectorGroup.affinePoint_zero, map_one, map_zero]
    funext i
    rfl

private theorem tangent_parameter (Y : lieKernel Ga k) :
    ∃ c : k, VectorGroup.affinePoint (R := .of k) D
      (fun _ : Fin 1 => TrivSqZeroExt.inr c) = Y.val := by
  obtain ⟨t, ht⟩ := VectorGroup.affinePoint_surjective (R := .of k) (d := 1) D Y.val
  have ht0 := fst_zero (k := k) t (by rw [ht]; exact Y.property)
  refine ⟨(t 0).snd, ?_⟩
  rw [← ht]
  congr 1
  funext i
  rw [Subsingleton.elim i 0]
  exact TrivSqZeroExt.ext ht0.symm rfl

/-- A root tangent gives an actual root group element acting to first order by
its bracket on every weight vector. -/
theorem firstOrder (α : X) (hα : α ∈ roots p.inclusion) (w : L)
    (hw : w ∈ weightSpace p.inclusion α) :
    ∃ g : Lie.AffinePoints G k, g ∈ (RelativeRoot.subgroup p.inclusion α).carrier _ ∧
      ∀ (β : X) (v : L), v ∈ weightSpace p.inclusion β →
        adjoint G k g v - v - ⁅w, v⁆ ∈ ⨆ m : ℕ, weightSpace p.inclusion (β + (m + 2) • α) := by
  let := VectorGroup.isAffineHom_groupScheme (CommRingCat.of k) 1
  let := p.isConnectedReductive.smooth
  let C := Lie.finiteCoordinates G
  obtain ⟨x, _, hxg, hx, hr⟩ := (splitRootSubgroup k G p.isConnectedReductive p.torus
    p.isSplitTorus p.inclusion p.isMaximalTorus α hα).1
  rw [← hr] at hw
  obtain ⟨Y, rfl⟩ := hw
  obtain ⟨c, hc⟩ := tangent_parameter Y.toMul
  let g := VectorGroup.affinePoint (R := .of k) K (fun _ : Fin 1 => c)
  refine ⟨g ≫ x.hom.hom, hxg.2.le _ (SubgroupFunctor.mem_range.mpr ⟨g, rfl⟩), ?_⟩
  intro β v hv
  refine remainder p C α x hx c (TrivSqZeroExt.inr c) 2 ?_ β v hv _ ?_
  · intro m hm
    rcases (show m = 0 ∨ m = 1 by omega) with rfl | rfl <;> simp
  · rw [MatrixRepresentation.affineAction_restrict, hc]
    have he := Lie.equiv_lieKernelMapLinear_ofId C v
    change C.equiv D _ = (fun i => algebraMap k (DualNumber k) (C.equiv K v i)) at he
    rw [← he, Lie.adjointRepresentation_affineAction]
    have h := Lie.equiv_adjoint_constant C v.toMul (Lie.targetMap x k Y.toMul)
    rw [← Lie.adjointDifferentialLieHom_apply_bracket C]
    funext i
    symm
    refine (congrArg TrivSqZeroExt.snd (congrFun h i)).trans ?_
    simp only [TrivSqZeroExt.snd_add, TrivSqZeroExt.snd_inl, TrivSqZeroExt.snd_inr, zero_add]
    rfl

private theorem toral_bracket (ξ : lieKernel p.torus.toGrp k) (α : X)
    (w : L) (hw : w ∈ weightSpace p.inclusion α) :
    ⁅toralVector p ξ, w⁆ = (Lie.characterValue α ξ.val : DualNumber k).snd • w := by
  let := p.isConnectedReductive.smooth
  let C := Lie.finiteCoordinates G
  apply (C.equiv K).injective
  rw [← Lie.adjointDifferentialLieHom_apply_bracket C, map_smul]
  exact Lie.adjointDifferentialFamily_targetMap_of_mem_weightSpace C p.inclusion hw ξ

/-- Put back the linear term in a first-order expansion. -/
theorem shifted_of_firstOrder {α : X} {w : L} (hw : w ∈ weightSpace p.inclusion α)
    {g : Lie.AffinePoints G k}
    (he : ∀ (β : X) (v : L), v ∈ weightSpace p.inclusion β →
      adjoint G k g v - v - ⁅w, v⁆ ∈ ⨆ m : ℕ, weightSpace p.inclusion (β + (m + 2) • α))
    (β : X) (v : L) (hv : v ∈ weightSpace p.inclusion β) :
    adjoint G k g v - v ∈ ⨆ m : ℕ, weightSpace p.inclusion (β + (m + 1) • α) := by
  let := p.isConnectedReductive.smooth
  let W := ⨆ m : ℕ, weightSpace p.inclusion (β + (m + 1) • α)
  have hle : (⨆ m : ℕ, weightSpace p.inclusion (β + (m + 2) • α)) ≤ W :=
    iSup_le fun m => le_iSup (fun n : ℕ => weightSpace p.inclusion (β + (n + 1) • α)) (m+1)
  have hb : ⁅w, v⁆ ∈ W := by
    apply Submodule.mem_iSup_of_mem 0
    rw [Nat.zero_add, one_smul, add_comm]
    exact Lie.lie_mem_weightSpace_add p.inclusion hw hv
  simpa only [sub_add_cancel] using W.add_mem (hle (he β v hv)) hb

/-- The root translation of a toral vector can be made inside the specified
root subgroup, with triangular action on all other weights. -/
theorem rootTranslation (ξ : lieKernel p.torus.toGrp k) (α : X) (hα : α ∈ roots p.inclusion)
    (hn : (Lie.characterValue α ξ.val : DualNumber k).snd ≠ 0) (w : L)
    (hw : w ∈ weightSpace p.inclusion α) :
    ∃ g : Lie.AffinePoints G k, g ∈ (RelativeRoot.subgroup p.inclusion α).carrier _ ∧
      adjoint G k g (toralVector p ξ) = w + toralVector p ξ ∧
      ∀ (β : X) (v : L), v ∈ weightSpace p.inclusion β →
        adjoint G k g v - v ∈ ⨆ m : ℕ, weightSpace p.inclusion (β + (m + 1) • α) := by
  let := p.isConnectedReductive.smooth
  let a := (Lie.characterValue α ξ.val : DualNumber k).snd
  let y := a⁻¹ • (-w)
  have hy : y ∈ weightSpace p.inclusion α := Submodule.smul_mem _ _ (neg_mem hw)
  obtain ⟨g, hg, he⟩ := firstOrder p α hα y hy
  refine ⟨g, hg, ?_, ?_⟩
  · have ht : toralVector p ξ ∈ weightSpace p.inclusion 0 := by
      rw [← principalGrade_zero_eq_weightSpace p, principalGrade, ite_eq_left rfl]
      exact SubgroupFunctor.mem_range.mpr ⟨ξ.val, rfl⟩
    have hz : (⨆ m : ℕ, weightSpace p.inclusion ((m + 2) • α)) = ⊥ := by
      apply bot_unique
      refine iSup_le fun m => ?_
      by_contra h
      obtain ⟨i, hi⟩ := p.isRootDatum.2.1 ▸ hα
      have hr := p.hasNoHigherRoots i (m + 2) (by omega)
      rw [hi, relativeRoots_eq_roots] at hr
      exact hr ⟨p.isSplitTorus.nsmul_ne_zero hα.1 (by omega), fun e => h e.le⟩
    have h := he 0 _ ht
    simp only [zero_add, hz, Submodule.mem_bot, sub_eq_zero] at h
    have hb : ⁅y, toralVector p ξ⁆ = w := by
      rw [← lie_skew, toral_bracket p ξ α y hy]
      exact (congrArg Neg.neg (smul_inv_smul₀ hn (-w))).trans (neg_neg w)
    exact sub_eq_iff_eq_add.mp (h.trans hb)
  · exact shifted_of_firstOrder p hy he

end Langlands.Endoscopy.Weighted.KostantRootAction
