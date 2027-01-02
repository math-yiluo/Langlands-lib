import Langlands.Stabilization.Descent.NonstandardLocalLift

/-! # Measured slice at a distinguished rational class -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Stabilization.Descent.Nonstandard.Local

open Global Endoscopy.Nonstandard Endoscopy.SimultaneousTransfer Filter MeasureTheory
open scoped _root_.Topology Classical

variable {F : Type} [Field F] [NumberField F] {v : Place F} {A B : LocalPin v}
  {T : Triple A B} {dg : AmbientHaar A} {dh : AmbientHaar B} {Y : Type}

namespace Data

/-- Auxiliary orbital rows in the slice. The distinguished rows are indexed
by the individual rational Lie orbits. Elsewhere only stable sums are used. -/
structure Slice (D : Data T dg dh) (p : NilParameter A) (q : NilParameter B) (b : Y) where
  aux : Tests.{0,0}
  point : Type
  value : aux.Test → point → ℂ
  orbit : aux.Index → Set point
  support : ∀ i t, Disjoint (Function.support (value t)) (orbit i) → aux.orbital i t = 0
  row : ∀ r : Row T dg dh, Fin r.left.n → (aux.Index →₀ ℂ)
  other : Y → Row T dg dh → (aux.Index →₀ ℂ)

namespace Slice

variable {D : Data T dg dh} {p : NilParameter A} {q : NilParameter B} {b : Y}
  (S : D.Slice p q b)

def read (w : S.aux.Index →₀ ℂ) := Finsupp.linearCombination ℂ S.aux.eval w

def Rational (x : S.aux.Q) (f : tests A) : Prop :=
  ∀ᶠ c in 𝓝 (0 : ℝ), ∀ r : Row T dg dh, r.AtValue p q c → ∀ i,
    (r.left.orbit i).form (D.first r i) f = S.read (S.row r i) x

def Stable (y : Y) (x : S.aux.Q) (f : tests A) : Prop :=
  ∀ᶠ c in 𝓝 (0 : ℝ), ∀ r : Row T dg dh, r.AtValue p q c →
    r.left.form (D.first r) f = S.read (S.other y r) x

/-- Existence of local descent representatives for raw auxiliary tests.
No compatibility with linear combinations or changes of representative
is required of the choices. -/
def Representable : Prop :=
  (∀ t, ∃ f, S.Rational (S.aux.classOf t) f) ∧
  ∀ y, y ≠ b → ∀ t, ∃ f, S.Stable y (S.aux.classOf t) f

/-- Submersion data. The test pushed to the auxiliary space is supported
on the image of the support. Its rational rows are computed by integration
in the direction variable, in the specified measure. -/
structure Patch where
  domain : Set A.lie
  tube : ∀ᶠ c in 𝓝 (0 : ℝ), ∀ X, p.val X = c → X ∈ domain
  direction : Type
  [measurable : MeasurableSpace direction]
  measure : Measure direction
  bump : direction → ℂ
  mass : ∫ g, bump g ∂measure = 1
  project : direction × A.lie → S.point
  allowed : Set (direction × A.lie → ℂ)
  product : ∀ f : tests A, tsupport f.val ⊆ domain →
    (fun z : direction × A.lie => bump z.1 * f.val z.2) ∈ allowed
  push : ↥allowed → S.aux.Test
  image : ∀ u, Function.support (S.value (push u)) ⊆ project '' Function.support u.val
  integrate : ∀ u, ∃ f : tests A, (∀ X, f.val X = ∫ g, u.val (g, X) ∂measure) ∧
    S.Rational (S.aux.classOf (push u)) f
  disjoint : ∀ y, y ≠ b → ∀ᶠ c in 𝓝 (0 : ℝ), ∀ r : Row T dg dh, r.AtValue p q c →
    ∀ i ∈ (S.other y r).support,
      Disjoint (project '' (Function.support bump ×ˢ domain)) (S.orbit i)

/-- Recovery of the branch maps, together with a lift in the patch and
a single projection separating the distinguished branch from all others. -/
def Recovers (P : S.Patch) (d : S.aux.Q →ₗ[ℂ] D.InvariantGerm p q)
    (τ : Y → S.aux.Q →ₗ[ℂ] D.StableGerm p q) : Prop :=
  (∀ x f, S.Rational x f → d x = (D.rationalKernel p q).mkQ f) ∧
  (∀ y, y ≠ b → ∀ x f, S.Stable y x f → τ y x = (D.stableKernel p q).mkQ f) ∧
  (∀ x f, d x = (D.rationalKernel p q).mkQ f → τ b x = (D.stableKernel p q).mkQ f) ∧
  (∀ f, ∃ u, d (S.aux.classOf (P.push u)) = (D.rationalKernel p q).mkQ f ∧
    ∀ y, y ≠ b → τ y (S.aux.classOf (P.push u)) = 0) ∧
  Function.Surjective d ∧
  ∃ m : Module.End ℂ S.aux.Q, m.comp m = m ∧ d.comp m = d ∧
    ∀ y, y ≠ b → (τ y).comp m = 0

end Slice
end Data

/-- Local reach and isolation by a measured pushforward in a single slice. -/
def NonstandardSliceStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {v : Place F} {A B : LocalPin v}
    {T : Triple A B} {dg : AmbientHaar A} {dh : AmbientHaar B} {Y : Type}
    {D : Data T dg dh} {p : NilParameter A} {q : NilParameter B} {b : Y}
    (S : D.Slice p q b) (P : S.Patch), S.Representable →
    ∃ d τ, S.Recovers P d τ

end Langlands.Stabilization.Descent.Nonstandard.Local
