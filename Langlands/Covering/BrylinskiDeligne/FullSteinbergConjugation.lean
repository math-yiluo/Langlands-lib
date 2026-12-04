import Langlands.Covering.BrylinskiDeligne.PinnedFullSteinbergProjection
import Langlands.Covering.BrylinskiDeligne.SteinbergRootGroupTorus

/-!
# Weyl and torus conjugation in the full Steinberg group

The full Steinberg group of the integral Chevalley data, and its torus-defect quotient, are root
groups in the sense of `SteinbergRootGroup.RootGroup`: their root generators satisfy (A) and
(B), generate, and map to the signed root points of any Chevalley model. They also satisfy the
rank-one relation (B′), and (B′) is exactly the conjugation of a root element by the Weyl word of
the same root. Together with the case of the other roots, which follows from (A) and (B)
(`simpleWeyl_conj_off_axis`), this gives the simple Weyl conjugation formula `SimpleWeylConj`,
for every root system, reducible or not.

As consequences, the torus words act on the root generators by the expected characters:
`h_α(a) x_β(u) h_α(a)⁻¹ = x_β(a ^ ⟨β, α^∨⟩ u)` (Steinberg, *Lectures on Chevalley Groups*,
Chapter 6, Lemma 37(d)) in the full Steinberg group itself, without relation (C).
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Covering.BrylinskiDeligne

open Langlands.GroupScheme Langlands.GroupScheme.SplitExistence SteinbergRootGroup
open HigherRankSteinberg (torusScale)

variable {J X Y : Type u} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum J X Y}
  {b : P.Base} [Finite J] [P.IsReduced] (D : ChevalleyLieData P b) {k : Type u} [Field k]
  (M : D.toChevalleyData.ChevGroup k)

/-- A root group whose root elements also satisfy the rank-one relation (B′) satisfies the simple
Weyl conjugation formula. -/
theorem simpleWeylConj_of_rankOne {D : ChevalleyLieData P b} {M : D.toChevalleyData.ChevGroup k}
    (R : RootGroup D M)
    (h1 : ((chevalleySteinbergData D .atLeastTwo).withRank .one).SatisfiesSteinbergRelations
      R.root) :
    SimpleWeylConj R := by
  apply simpleWeylConj_of_self R
  intro i a t
  have he : w R i a * x R i t * w R i (-a) =
      x R (negIndex P i) (-((a : k) ^ (-2 : ℤ)) * t) := h1.2 i a t
  rw [w_inv, he]
  congr 2
  rw [Units.val_inv_eq_inv_val, inv_pow, zpow_neg, zpow_two, sq]

/-- The full Steinberg group of the Chevalley presentation data as a root group over a Chevalley
model: the root generators satisfy (A) and (B), generate, and evaluate to the signed root
points. -/
def fullSteinbergRootGroup : RootGroup D M where
  G := FullSteinbergGroup k (chevalleySteinbergData D .atLeastTwo)
  root := FullSteinbergGroup.rootGenerator _
  satisfiesSteinbergRelations :=
    (FullSteinbergGroup.rootGenerator_satisfiesFullSteinbergRelations _).2
  closure_eq_top := by
    rw [← PresentedGroup.closure_range_of
      ((chevalleySteinbergData D .atLeastTwo).fullSteinbergRelations (F := k))]
    rfl
  projection := FullSteinbergGroup.evaluate _ (fun j t ↦ M.steinbergX j t)
    (chevalleySteinbergData_satisfiesFullSteinbergRelations D M .atLeastTwo)
  projection_root := FullSteinbergGroup.evaluate_rootGenerator _ _ _

/-- The full torus-defect quotient of the Chevalley presentation data as a root group over a
Chevalley model. -/
def fullTorusRootGroup : RootGroup D M where
  G := FullTorusDefectQuotient k (chevalleySteinbergData D .atLeastTwo)
  root := FullTorusDefectQuotient.rootGenerator _
  satisfiesSteinbergRelations :=
    (FullTorusDefectQuotient.rootGenerator_satisfiesFullSteinbergRelations _).2
  closure_eq_top := by
    rw [← PresentedGroup.closure_range_of
      ((chevalleySteinbergData D .atLeastTwo).fullTorusQuotientRelations (F := k))]
    rfl
  projection := FullTorusDefectQuotient.evaluate _ (fun j t ↦ M.steinbergX j t)
    (chevalleySteinbergData_satisfiesFullSteinbergRelations D M .atLeastTwo)
    (chevalleySteinbergData_satisfiesTorusRelations D M .atLeastTwo)
  projection_root := FullTorusDefectQuotient.evaluate_rootGenerator _ _ _ _

/-- The root generators of the full torus-defect quotient satisfy relation (C). -/
theorem fullTorusRootGroup_satisfiesTorusRelations :
    (chevalleySteinbergData D .atLeastTwo).SatisfiesTorusRelations (fullTorusRootGroup D M).root :=
  FullTorusDefectQuotient.rootGenerator_satisfiesTorusRelations _

/-- The simple Weyl conjugation formula holds in the full Steinberg group. -/
theorem simpleWeylConj_fullSteinbergRootGroup : SimpleWeylConj (fullSteinbergRootGroup D M) :=
  simpleWeylConj_of_rankOne _ (FullSteinbergGroup.rootGenerator_satisfiesFullSteinbergRelations _).1

/-- The simple Weyl conjugation formula holds in the full torus-defect quotient. -/
theorem simpleWeylConj_fullTorusRootGroup : SimpleWeylConj (fullTorusRootGroup D M) :=
  simpleWeylConj_of_rankOne _
    (FullTorusDefectQuotient.rootGenerator_satisfiesFullSteinbergRelations _).1

omit [Finite J] [P.IsReduced] in
/-- The torus scale of a coroot on a root is the unit raised to the pairing. -/
theorem torusScale_eq_zpow (i : J) (a : kˣ) (j : J) :
    torusScale (P := P) i a j = a ^ P.pairing j i :=
  rfl

variable [Module.Finite ℤ X] [Module.Free ℤ X]

include M in
/-- In the full Steinberg group, conjugation by the torus word `h_α(a)` scales the root generator
`x_β(u)` by `a ^ ⟨β, α^∨⟩` (Steinberg, Lemma 37(d)); relation (C) is not needed. The Chevalley
model `M` enters only through the proof. -/
theorem FullSteinbergGroup.torusWord_conj_rootGenerator (α β : J) (a : kˣ) (u : k) :
    FullSteinbergGroup.torusWord (chevalleySteinbergData D .atLeastTwo) α a *
        FullSteinbergGroup.rootGenerator _ β u *
        (FullSteinbergGroup.torusWord (chevalleySteinbergData D .atLeastTwo) α a)⁻¹ =
      FullSteinbergGroup.rootGenerator _ β (((a ^ P.pairing β α : kˣ) : k) * u) :=
  by
  have he := torusWord_conj_x (simpleWeylConj_fullSteinbergRootGroup D M) α a β u
  rw [torusScale_eq_zpow] at he
  exact he

include M in
/-- In the full torus-defect quotient, conjugation by the torus word `h_α(a)` scales the root
generator `x_β(u)` by `a ^ ⟨β, α^∨⟩`. -/
theorem FullTorusDefectQuotient.torusWord_conj_rootGenerator (α β : J) (a : kˣ) (u : k) :
    FullTorusDefectQuotient.torusWord (chevalleySteinbergData D .atLeastTwo) α a *
        FullTorusDefectQuotient.rootGenerator _ β u *
        (FullTorusDefectQuotient.torusWord (chevalleySteinbergData D .atLeastTwo) α a)⁻¹ =
      FullTorusDefectQuotient.rootGenerator _ β (((a ^ P.pairing β α : kˣ) : k) * u) :=
  by
  have he := torusWord_conj_x (simpleWeylConj_fullTorusRootGroup D M) α a β u
  rw [torusScale_eq_zpow] at he
  exact he

end Langlands.Covering.BrylinskiDeligne
