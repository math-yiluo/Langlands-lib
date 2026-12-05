import Langlands.Covering.BrylinskiDeligne.PinnedFullSteinbergPresentationProof
import Langlands.Covering.BrylinskiDeligne.FullSteinbergCentralKernel
import Langlands.Covering.BrylinskiDeligne.FullSteinbergDiagonal

/-! # Steinberg's universality theorem for the full pinned Steinberg group

Steinberg, *Lectures on Chevalley Groups*, Chapter 7, Theorem 10, for a root system that may be
reducible and may have components of rank one: over an infinite field, or a finite field with
more than four elements which does not have nine elements when some simple root is orthogonal to
all other simple roots, the full Steinberg group is a universal central extension of the rational
points of the split simply connected group.

The proof has three parts.

* The full Steinberg group is perfect (`FullSteinbergGroup.isPerfect`) and a central extension of
  its full torus-defect quotient (`FullSteinbergGroup.isCentralExtension_toTorusDefectQuotient`).
* The full torus-defect quotient maps isomorphically onto the rational points
  (`pinnedFullSteinbergPresentation`).
* Every central extension of the full torus-defect quotient receives a map from the full
  Steinberg group over it (`FullSteinbergGroup.exists_hom_comp_eq_toTorusDefectQuotient`): the
  root generators of the quotient have lifts satisfying (A), (B) and (B′), by the generic
  lifting theorem `HigherRankSteinberg.exists_lift_satisfiesFullSteinbergRelations` together with
  the commutation of lifts of root elements of the same root
  (`HigherRankSteinberg.liftsCommute`).
-/

universe w u

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Covering.BrylinskiDeligne

open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence Langlands.GroupTheory
  HigherRankSteinberg

section Lift

variable {J X Y : Type u} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum J X Y}
  {b : P.Base} [Finite J] [P.IsReduced] (D : ChevalleyLieData P b) {k : Type u} [Field k]
  (M : D.toChevalleyData.ChevGroup k) [Module.Finite ℤ X] [Module.Free ℤ X]

include M in
/-- Over an infinite field, or a finite field with more than four elements which does not have
nine elements when some simple root is orthogonal to all other simple roots, every central
extension of the full torus-defect quotient receives a homomorphism from the full Steinberg group
over the quotient map (Steinberg, Chapter 7, proof of Theorem 10). The Chevalley model `M` enters
only through the proof. -/
theorem FullSteinbergGroup.exists_hom_comp_eq_toTorusDefectQuotient
    (hfield : Infinite k ∨ (4 < Nat.card k ∧ (Nat.card k ≠ 9 ∨
      ∀ a ∈ b.support, ∃ c ∈ b.support, c ≠ a ∧ P.pairing a c ≠ 0)))
    {H : Type*} [Group H]
    {q : H →* FullTorusDefectQuotient k (chevalleySteinbergData D .atLeastTwo)}
    (hq : IsCentralExtension q) :
    ∃ f : FullSteinbergGroup k (chevalleySteinbergData D .atLeastTwo) →* H,
      q.comp f = FullSteinbergGroup.toTorusDefectQuotient _ := by
  have hsize : Infinite k ∨ 4 < Nat.card k := by
    rcases hfield with h | h
    · exact Or.inl h
    · exact Or.inr h.1
  let R := fullTorusRootGroup D M
  have hx : (chevalleySteinbergData D .atLeastTwo).SatisfiesFullSteinbergRelations R.root :=
    FullTorusDefectQuotient.rootGenerator_satisfiesFullSteinbergRelations _
  have hC : (chevalleySteinbergData D .atLeastTwo).SatisfiesTorusRelations R.root :=
    fullTorusRootGroup_satisfiesTorusRelations D M
  have hT : ∀ (i : J) (a : kˣ) (j : J) (t : k),
      (chevalleySteinbergData D .atLeastTwo).torusWord R.root i a * R.root j t *
          ((chevalleySteinbergData D .atLeastTwo).torusWord R.root i a)⁻¹ =
        R.root j ((torusScale (P := P) i a j : k) * t) :=
    SteinbergRootGroup.torusWord_conj_x (simpleWeylConj_fullTorusRootGroup D M)
  have hW : ∀ i ∈ b.support, ∀ j : J, ∃ ε : kˣ, ∀ t : k,
      (chevalleySteinbergData D .atLeastTwo).weylWord R.root i 1 * R.root j t *
          ((chevalleySteinbergData D .atLeastTwo).weylWord R.root i 1)⁻¹ =
        R.root (P.reflectionPerm i j) ((ε : k) * t) :=
    fun i hi j => ⟨SteinbergRootGroup.weylScale D ⟨i, hi⟩ 1 j,
      simpleWeylConj_fullTorusRootGroup D M ⟨i, hi⟩ 1 j⟩
  have hρ : ∀ j t, SteinbergRootGroup.matrixProjection R (R.root j t) = D.toChevalleyData.x j
      ((ChevalleyData.signUnit (k := k) (D.toChevalleyData.steinbergSign j) : k) * t) :=
    SteinbergRootGroup.matrixProjection_x R
  obtain ⟨y, hy, hys⟩ := exists_lift_satisfiesFullSteinbergRelations D hq hT hx hC
    (SteinbergRootGroup.matrixProjection R) hρ
    (fun r => liftsCommute D hq hT hx (SteinbergRootGroup.matrixProjection R) hρ hW hfield r)
    hsize
  refine ⟨FullSteinbergGroup.evaluate _ y hys, FullSteinbergGroup.hom_ext _ fun α t => ?_⟩
  rw [MonoidHom.comp_apply, FullSteinbergGroup.evaluate_rootGenerator, hy,
    FullSteinbergGroup.toTorusDefectQuotient_rootGenerator]
  rfl

end Lift

set_option backward.isDefEq.respectTransparency false in
/-- Steinberg's universality theorem for the full pinned Steinberg group: over an infinite field,
or a finite field with more than four elements which does not have nine elements when some simple
root is orthogonal to all other simple roots, the projection from the full Steinberg group to the
rational points of a pinned split simply connected group is a universal central extension. -/
theorem pinnedFullSteinbergUniversal : PinnedFullSteinbergUniversalStatement.{w, u} := by
  classical
  intro k _ G _ p hsc hfield D M
  let _ : Module.Finite ℤ (characterLattice p.torus) :=
    (TorusSurjectionIsogenySection.characterLattice_free_finite p.isSplitTorus).2
  let _ : Module.Free ℤ (characterLattice p.torus) :=
    (TorusSurjectionIsogenySection.characterLattice_free_finite p.isSplitTorus).1
  let _ : p.rootDatum.IsReduced := p.isReduced
  have hsize : Infinite k ∨ 4 < Nat.card k := by
    rcases hfield with h | h
    · exact Or.inl h
    · exact Or.inr h.1
  obtain ⟨a, ha⟩ := exists_unit_pow_ne_one hsize (d := 2) (by norm_num) (by norm_num)
  have hbij := pinnedFullSteinbergPresentation k G p hsc M
  let e := MulEquiv.ofBijective (pinnedFullTorusDefectProjection p M) hbij
  have hproj : pinnedFullSteinbergProjection p M =
      e.toMonoidHom.comp (FullSteinbergGroup.toTorusDefectQuotient _) :=
    (pinnedFullTorusDefectProjection_comp p M).symm
  have : Group.IsPerfect (FullSteinbergGroup k (chevalleySteinbergData D .atLeastTwo)) :=
    FullSteinbergGroup.isPerfect _ a ha
  have hcent := FullSteinbergGroup.isCentralExtension_toTorusDefectQuotient D M
  rw [hproj]
  refine IsUniversalCentralExtension.of_exists_lift (hcent.postcomp e) ?_
  intro H _ q hq
  obtain ⟨f, hf⟩ :=
    FullSteinbergGroup.exists_hom_comp_eq_toTorusDefectQuotient D M hfield (hq.postcomp e.symm)
  refine ⟨f, ?_⟩
  rw [← hf]
  ext g
  simp

end Langlands.Covering.BrylinskiDeligne
