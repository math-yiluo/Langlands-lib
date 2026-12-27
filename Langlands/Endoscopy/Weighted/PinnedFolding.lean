import Langlands.Endoscopy.Weighted.PinnedLevi
import Mathlib.GroupTheory.Perm.Cycle.Basic

/-! # Lifting reflections by folding the source root datum -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj
open Langlands.Endoscopy.Weighted.LogGerm

namespace Langlands.Endoscopy.Weighted.PinningClasses.PinnedLevi
open OrbitalTranslation TransferFactor TwistedTransferFactor

section Roots
variable {RIdx M N : Type*} [AddCommGroup M] [AddCommGroup N] (P : RootDatum RIdx M N)

/-- The product acts by subtracting the sum of the individual corrections. -/
theorem orthogonal_product (S : Finset RIdx) (h : (S : Set RIdx).Pairwise P.IsOrthogonal) :
    ∃ w : P.weylGroup, ∀ x : M, w.val.weightEquiv x =
      x - ∑ i ∈ S, P.coroot' i x • P.root i := by
  classical
  induction S using Finset.induction_on with
  | empty =>
    refine ⟨1, fun x => ?_⟩
    rw [Finset.sum_empty, sub_zero]
    rfl
  | @insert a S ha ih =>
    have hs : (S : Set RIdx).Pairwise P.IsOrthogonal :=
      h.mono (by simp)
    obtain ⟨w, hw⟩ := ih hs
    refine ⟨RootPairing.weylGroup.ofIdx P a * w, fun x => ?_⟩
    change P.reflection a (w.val.weightEquiv x) = _
    have he : ∀ i ∈ S, P.reflection a (P.root i) = P.root i := by
      intro i hi
      exact (h (Finset.mem_insert_of_mem hi) (Finset.mem_insert_self a S)
        (by rintro rfl; exact ha hi)).reflection_apply_left
    rw [hw, map_sub, map_sum, Finset.sum_insert ha]
    conv_lhs =>
      rhs
      arg 2
      ext i
      rw [map_zsmul]
    rw [Finset.sum_congr rfl (fun i hi => congrArg (fun z => P.coroot' i x • z) (he i hi)),
      RootPairing.reflection_apply, sub_add_eq_sub_sub]

variable {P} (e : P.Equiv P)

private theorem cycle_coroot [Finite RIdx] {i j : RIdx} (h : Equiv.Perm.SameCycle e.indexEquiv i j)
    {x : M} (hx : e.weightEquiv x = x) : P.coroot' j x = P.coroot' i x := by
  obtain ⟨n, rfl⟩ := h.exists_nat_pow_eq
  clear h
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pow_succ', Equiv.Perm.mul_apply]
    exact (by simpa only [hx] using e.coroot'_weightEquiv ((e.indexEquiv ^ n) i) x :
      P.coroot' (e.indexEquiv ((e.indexEquiv ^ n) i)) x = _).trans ih

/-- The product over one orbit commutes with the diagram automorphism and
restricts to a single correction on the fixed lattice. -/
theorem orbit_product [Finite RIdx] (i : RIdx) (S : Finset RIdx)
    (hs : ∀ j, j ∈ S ↔ Equiv.Perm.SameCycle e.indexEquiv i j)
    (h : (S : Set RIdx).Pairwise P.IsOrthogonal) :
    ∃ w : P.weylGroup,
      (∀ x, e.weightEquiv (w.val.weightEquiv x) = w.val.weightEquiv (e.weightEquiv x)) ∧
      ∀ x, e.weightEquiv x = x → w.val.weightEquiv x = x - P.coroot' i x • ∑ j ∈ S, P.root j := by
  obtain ⟨w, hw⟩ := orthogonal_product P S h
  refine ⟨w, ?_, ?_⟩
  · intro x
    rw [hw, hw, map_sub, map_sum]
    congr 1
    refine Finset.sum_bij (fun j _ => e.indexEquiv j)
      (fun j hj => (hs _).mpr ((hs _).mp hj).apply_right)
      (fun _ _ _ _ he => e.indexEquiv.injective he) ?_ ?_
    · intro j hj
      exact ⟨e.indexEquiv.symm j, (hs _).mpr ((hs _).mp hj).symm_apply_right,
        e.indexEquiv.apply_symm_apply _⟩
    · intro j _
      rw [map_zsmul, e.coroot'_weightEquiv]
      simp [RootPairing.Hom.root_weightMap_apply]
  · intro x hx
    rw [hw, Finset.smul_sum]
    congr 1
    exact Finset.sum_congr rfl fun j hj => by rw [cycle_coroot e ((hs _).mp hj) hx]

end Roots

universe u v
variable {K : Type v} [Field K] {H L G : GroupScheme (Spec (CommRingCat.of K))}
  [IsAffineHom H.X.hom] [IsAffineHom L.X.hom] {Y : Type*} {Q : TwistedSpace (rationalPoints H) Y}
  {A : CommGroupScheme (Spec (CommRingCat.of K))} {θ : G ≅ G} {D : PinningClasses H Q}
  (V : D.PinnedLevi L A θ)

/-- The source diagram action and the paired norm and restriction formulas
for each target root. The orbit consists of mutually orthogonal roots,
using the root given by a pair sum when the original roots are adjacent. -/
structure Folding where
  diagram : V.p.rootDatum.Equiv V.p.rootDatum
  simple : ∀ a : V.p.base.support, diagram.indexEquiv a = (V.act.simple a).val
  pullback : ∀ χ, diagram.weightEquiv χ = V.τ.inv ≫ χ
  orbit : ∀ α : D.pin.rootIndex, ∃ (β : V.p.rootIndex) (S : Finset V.p.rootIndex) (m : ℤ),
    (m = 1 ∨ m = 2) ∧
    (∀ j, j ∈ S ↔ Equiv.Perm.SameCycle diagram.indexEquiv β j) ∧
    (S : Set V.p.rootIndex).Pairwise V.p.rootDatum.IsOrthogonal ∧
    V.lattice (D.pin.rootDatum.root α) = m • ∑ j ∈ S, V.p.rootDatum.root j ∧
    ∀ χ, V.p.rootDatum.coroot' β (V.lattice χ) = m * D.pin.rootDatum.coroot' α χ

namespace Folding
variable {V} (f : V.Folding)

private theorem intertwine (w : V.p.rootDatum.weylGroup) (x : characterLattice V.p.torus) :
    f.diagram.weightEquiv (w.val.weightEquiv x) =
      (V.act.weyl w).val.weightEquiv (f.diagram.weightEquiv x) := by
  obtain ⟨N, hN⟩ := canonicalTitsProduct K L V.p
  obtain ⟨l, rfl, hmin⟩ := hN.1 w
  clear hmin
  induction l with
  | nil => rw [List.map_nil, List.prod_nil, map_one]; rfl
  | cons a l ih =>
    rw [List.map_cons, List.prod_cons, map_mul, V.act.reflection]
    change f.diagram.weightEquiv (V.p.rootDatum.reflection a _) =
      V.p.rootDatum.reflection (V.act.simple a) _
    rw [f.diagram.weightEquiv_reflection, f.simple]
    exact congrArg (V.p.rootDatum.reflection (V.act.simple a)) ih

theorem comparison (f : V.Folding) : V.Comparison := by
  intro α
  obtain ⟨β, S, m, _, ho, hp, hr, hc⟩ := f.orbit α
  obtain ⟨w, hw, he⟩ := orbit_product f.diagram β S ho hp
  refine ⟨w, ?_, ?_⟩
  · apply Subtype.ext
    apply RootPairing.Equiv.weightHom_injective
    refine LinearEquiv.ext fun x => ?_
    obtain ⟨y, rfl⟩ := f.diagram.weightEquiv.surjective x
    exact (f.intertwine w y).symm.trans (hw y)
  · intro χ
    have fix : f.diagram.weightEquiv (V.lattice χ) = V.lattice χ := by
      rw [f.pullback]
      have h := (V.invariants.2 _).mp ⟨χ, rfl⟩
      exact (congrArg (fun z => V.τ.inv ≫ z) h.symm).trans (by simp)
    rw [he _ fix, hc, RootPairing.reflection_apply, map_sub, map_zsmul, hr, mul_comm m,
      mul_smul]

end Folding
end Langlands.Endoscopy.Weighted.PinningClasses.PinnedLevi
