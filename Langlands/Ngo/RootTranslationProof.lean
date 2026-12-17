import Langlands.Ngo.RootTranslation
import Langlands.GroupScheme.Absolute.SplitRootSubgroupProof
import Langlands.GroupScheme.Lie.ElementCentralizerRepresentability
import Langlands.GroupScheme.Reductive.AdjointWeightBasis
import Langlands.GroupScheme.MatrixRepresentation.AdditiveInvariantSubspaces

/-! # Conjugation by a root subgroup in the adjoint representation -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Opposite Langlands.GroupScheme
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option maxRecDepth 4096

namespace Langlands.Ngo
namespace RootTranslation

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

private theorem solve (t u : DualNumber k) (ht : t.fst = 0) (hu : u.fst = 1)
    (hn : u.snd ≠ 0) : ∃ c : k, t + u * TrivSqZeroExt.inl c = TrivSqZeroExt.inl c := by
  refine ⟨-t.snd / u.snd, TrivSqZeroExt.ext ?_ ?_⟩
  · simp [ht, hu]
  · simp [TrivSqZeroExt.snd_mul, mul_comm]
    field_simp
    ring

private theorem conjugate {H : Type*} [Group H] (a b z : H)
    (h : z * (a * b * a⁻¹) = b) : b * a * b⁻¹ = z * a := by
  rw [← mul_assoc, ← mul_assoc, mul_inv_eq_iff_eq_mul] at h
  rw [mul_inv_eq_iff_eq_mul, h]

private theorem translate (ξ : lieKernel p.torus.toGrp k) (α : characterLattice p.torus)
    (hn : (Lie.characterValue α ξ.val : DualNumber k).snd ≠ 0)
    (x : Ga ⟶ G) (hx : VectorGroup.IsTorusEquivariant p.inclusion x α)
    (Y : lieKernel Ga k) :
    ∃ c : k, adjoint G k (VectorGroup.affinePoint (R := .of k) K
        (fun _ : Fin 1 => c) ≫ x.hom.hom) (toralVector p ξ) =
      Additive.ofMul (Lie.targetMap x k Y) + toralVector p ξ := by
  obtain ⟨t, ht⟩ := VectorGroup.affinePoint_surjective (R := .of k) (d := 1) D Y.val
  have ht0 := fst_zero (k := k) t (by rw [ht]; exact Y.property)
  obtain ⟨c, hc⟩ := solve (t 0) (Lie.characterValue α ξ.val) ht0 (fst_one p α ξ) hn
  refine ⟨c, ?_⟩
  apply Additive.toMul.injective
  apply Subtype.ext
  let g : Lie.AffinePoints G k := VectorGroup.affinePoint (R := .of k) K
    (fun _ : Fin 1 => c) ≫ x.hom.hom
  let a : Lie.AffinePoints G (DualNumber k) := ξ.val ≫ p.inclusion.hom.hom
  change Lie.constant G g * a * (Lie.constant G g)⁻¹ = (Y.val ≫ x.hom.hom) * a
  apply conjugate
  have hg : Lie.constant G g = VectorGroup.affinePoint (R := .of k) D
      (fun _ : Fin 1 => TrivSqZeroExt.inl c) ≫ x.hom.hom := by
    unfold g
    rw [Lie.constant, Lie.affineMap_apply, ← Category.assoc, affinePoint_naturality]
    rfl
  unfold a
  rw [hg, hx.affinePoint_conjugation D ξ.val (TrivSqZeroExt.inl c), ← ht,
    ← MonObj.mul_comp, ← VectorGroup.affinePoint_add]
  congr 2
  funext i
  rw [Subsingleton.elim i 0]
  exact hc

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

private theorem expansion {d : ℕ} (ρ : MatrixRepresentation Ga (Fin d)) (v : Fin d → k) :
    ∃ N : ℕ, ∀ c : k, ρ.affineAction K (VectorGroup.affinePoint (R := .of k) K
      (fun _ : Fin 1 => c)) v - v =
        ∑ m ∈ Finset.range N, (c ^ m - (0 : k) ^ m) • dividedPower ρ m v := by
  obtain ⟨N, hN⟩ :=
    MatrixRepresentation.AdditiveInvariantSubspaces.linearFunctional_affineAction_eq_sum ρ v
  have h (c : k) : ρ.affineAction K (VectorGroup.affinePoint (R := .of k) K
      (fun _ : Fin 1 => c)) v =
        ∑ m ∈ Finset.range N, c ^ m • dividedPower ρ m v :=
    hN K c (LinearMap.id : k →ₗ[k] k)
  have h0 := h 0
  rw [show (fun _ : Fin 1 => (0 : k)) = 0 from rfl, VectorGroup.affinePoint_zero,
    map_one] at h0
  refine ⟨N, fun c => ?_⟩
  simp only [sub_smul, Finset.sum_sub_distrib, ← h c, ← h0]
  rfl

set_option synthInstance.maxHeartbeats 100000 in
private theorem shifted {d : ℕ} (C : Lie.FiniteCoordinates G d)
    (α : characterLattice p.torus) (x : Ga ⟶ G)
    (hx : VectorGroup.IsTorusEquivariant p.inclusion x α) (c : k)
    (β : characterLattice p.torus) (v : Additive (lieKernel G k))
    (hv : v ∈ weightSpace p.inclusion β) :
    adjoint G k (VectorGroup.affinePoint (R := .of k) K (fun _ : Fin 1 => c) ≫ x.hom.hom)
        v - v ∈ ⨆ m : ℕ, weightSpace p.inclusion (β + (m + 1) • α) := by
  obtain ⟨N, hN⟩ := expansion ((Lie.adjointRepresentation C).restrict x) (C.equiv K v)
  have h := hN c
  rw [MatrixRepresentation.affineAction_restrict, Lie.adjointRepresentation_affineAction,
    ← map_sub] at h
  rw [← (C.equiv K).symm_apply_apply (_ - v), h, map_sum]
  apply Submodule.sum_mem
  intro m _
  cases m with
  | zero => simp
  | succ m =>
    rw [map_smul]
    apply Submodule.smul_mem
    apply Submodule.mem_iSup_of_mem m
    rw [weight_iff p C, LinearEquiv.apply_symm_apply]
    exact SplitPinning.dividedPower_mem_representationWeightSpace_of_equivariant
      (p := p) hx (Lie.adjointRepresentation C) (m + 1) ((weight_iff p C β v).mp hv)

end RootTranslation

/-- Root subgroups translate toral vectors and act triangularly on weight vectors. -/
theorem rootTranslation : RootTranslationStatement.{u} := by
  intro k _ G _ p ξ α hα hn w hw
  let := VectorGroup.isAffineHom_groupScheme (CommRingCat.of k) 1
  let := p.isConnectedReductive.smooth
  obtain ⟨x, _, _, hx, hr⟩ := (splitRootSubgroup k G p.isConnectedReductive p.torus
    p.isSplitTorus p.inclusion p.isMaximalTorus α hα).1
  rw [← hr] at hw
  obtain ⟨Y, rfl⟩ := hw
  obtain ⟨c, hc⟩ := RootTranslation.translate p ξ α hn x hx Y.toMul
  exact ⟨_, hc, RootTranslation.shifted p (Lie.finiteCoordinates G) α x hx c⟩

end Langlands.Ngo
