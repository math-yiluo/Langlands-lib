import Langlands.Stabilization.Descent.DescentCorrection

/-! # The two evaluations at one triple of VII.9.7 -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Stabilization.Descent

open Global Field StableParameters DescentMarking DescentRefinement DescentAssembly
open DescentIndividual DescentScalar DescentComparison Filter
open Endoscopy.Weighted.OrbitalGerm
open scoped Classical

universe u v w r s

namespace DescentSummand

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
  {G H : Nonstandard.Pinned F} {T : Endoscopy.Nonstandard.Triple G H}
  {P : DescentPlaces F} {I : Finset P.D.Y} (Y : Family.{v,w} P V I) (h : Y.H)
  (R : Nonstandard.Presentation.{s} T V)

/-- The first cover and local product expansions for one presentation. -/
structure Germ where
  near : Filter R.U.input.stable.Index
  finite : ∀ a, Fintype (Relevant Y h a)
  pull : (Y.o h).group.stable.Q →ₗ[ℂ] R.U.input.stable.Q
  D : Dist R.U.input.stable
  J : Type
  [terms : Fintype J]
  left : R.U.input.stable.Index → J → V → ℂ
  right : R.U.input.stable.Index → J → (a : V) → Relevant Y h a → ℂ
  c : ∀ a, Relevant Y h a → ℂ
  δ : ∀ a, Relevant Y h a → ℂˣ

namespace Germ

attribute [instance] terms

variable {Y h R} (B : Germ Y h R)

/-- Local comparison and factorization of the three products on p. 832. -/
def Laws (g : R.U.input.ordinary.Test) (j : ∀ x : Y.Profiles h, (Y.row h x).J) : Prop :=
  let A := R.U.input.stable
  let _ := B.finite
  B.D ∈ geometricAt A B.near ∧
  (B.D.comp A.classOf).comp R.U.input.ordinary.classOf = R.C.value R.D.dg ∧
  B.D.comp B.pull = (↑(Y.o h).τ : ℂ)⁻¹ • (Y.o h).unipotent ∧
  (∀ x : Y.Profiles h, (Y.c x.val : ℂ) = ∏ a, B.c a (Product.entry x a)) ∧
  (∀ x : Y.Profiles h, (Y.row h x).δ (j x) = ∏ a, B.δ a (Product.entry x a)) ∧
  ∀ᶠ i in B.near,
    A.eval i (A.classOf (R.U.input.ordinary.classOf g)) =
      ∑ b, ∏ a, B.left i b a ∧
    (∀ x : Y.Profiles h, A.eval i (B.pull (Y.row h x).f) =
      ∑ b, ∏ a, B.right i b a (Product.entry x a)) ∧
    ∀ b a, B.left i b a =
      ∑ d, B.c a d * (B.δ a d : ℂ) * B.right i b a d

end Germ

variable {E : Expansion.{u} F V} {K : E.Torus} {p : Pair E.C}
  (B : Data.{u,v,w,r} K p) (z : K.Triple p)

/-- The second covering calculation for an arbitrary scalar value. -/
def Cover (f : (E.S.input E.i).ordinary.Q) (b : ℂ) : Prop :=
  let j := K.q z.1
  let q := z.2.val
  let D := E.D (E.child j) q.classOf
  let K := E.H (E.child j).val
  let g := transfer E j f
  let a := numbers E D.model.ambient.tau j
  Regular E D.model.ambient.tau j ∧ a.child = D.model.ambient.tau ∧
  Nonempty ((E.B j).central q.mu ≃ (B.Y.o (B.π z)).weyl) ∧
  (∃ vol : ℝ, B.Y.C = a.constant vol ∧
    (D.model.central.tau : ℂ)⁻¹ * D.stableUnipotent
      (D.descent ((E.S.input (E.child j).val).stable.classOf g)) = (vol : ℂ)⁻¹ * b) ∧
  ∃ (I G : Type) (_ : Group I) (_ : Group G)
    (_ : MulDistribMulAction (absoluteGaloisGroup F) I)
    (_ : MulDistribMulAction (absoluteGaloisGroup F) G)
    (U : DescentInclusion (absoluteGaloisGroup F) I G) (C : DescentComponents U),
    Nonempty (DescentFixed.Diagram K q C) ∧
    Nonempty (DescentXi.Projection (A := E.S.input (E.child j).val) D.epsilon C.Q)

/-- The invariant sum in the profiles, retaining the term labelled by `z`. -/
def invariant : ℂ :=
  let h := B.π z
  B.Y.C * (B.Y.o h).factor * ∑ x : B.Y.Profiles h,
    (B.Y.c x.val : ℂ) * ((B.Y.row h x).δ (B.rows h x ⟨z, rfl⟩) : ℂ) *
      (B.Y.o h).unipotent (B.Y.row h x).f

/-- The two evaluations share the same constant and Weyl order. -/
def Values (f : (E.S.input E.i).ordinary.Q) (a b : ℂ) : Prop :=
  let c := (B.Y.C : ℂ) * Nat.card (B.Y.o (B.π z)).weyl
  ((DescentCorrection.order K p z : ℂ)^2)⁻¹ * K.contribution p z f = c * b ∧
    invariant B z = c * a

/-- The second covering identity and the first local products at independent tests. -/
def Tests (f : (E.S.input E.i).ordinary.Q) (g : R.U.input.ordinary.Test)
    (k : R.W.input.ordinary.Test) : Prop :=
  Cover B z f (R.E.value R.D.dh k) ∧
    ∃ A : Germ B.Y (B.π z) R, A.Laws g (fun x => B.rows (B.π z) x ⟨z, rfl⟩)

end DescentSummand

open DescentSummand

/-- Evaluation before any comparison between the two tests. The row form applies
on the complement of the distinguished occurrence. -/
def DescentSummandStatement : Prop :=
  DescentComponentsStatement → DescentFixedStatement → DescentXiStatement.{u} →
  DescentScalarStatement.{u,v,w,s} →
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}
    {E : Expansion.{u} F V} {K : E.Torus} {p : Pair E.C}
    (B : Data.{u,v,w,r} K p) (z : K.Triple p) (f : (E.S.input E.i).ordinary.Q),
    (∀ {G H : Nonstandard.Pinned F} {T : Endoscopy.Nonstandard.Triple G H}
      (R : Nonstandard.Presentation.{s} T V) (g : R.U.input.ordinary.Test)
      (k : R.W.input.ordinary.Test), Tests R B z f g k →
        Values B z f (R.C.value R.D.dg g) (R.E.value R.D.dh k)) ∧
    ∀ {M : Nonstandard.Presentations.{s}} (a : M.Row V),
      DescentCorrection.Covering B f (B.π z) z a →
      ∀ A : Product B.Y (B.π z) a, A.Laws (fun x => B.rows (B.π z) x ⟨z, rfl⟩) →
        Values B z f a.first a.second

end Langlands.Stabilization.Descent
