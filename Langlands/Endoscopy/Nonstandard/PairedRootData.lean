import Mathlib.LinearAlgebra.RootSystem.Base
import Mathlib.LinearAlgebra.RootSystem.WeylGroup
import Mathlib.LinearAlgebra.RootSystem.Reduced
import Mathlib.LinearAlgebra.TensorProduct.Lift
import Mathlib.LinearAlgebra.TensorProduct.Tower
import Mathlib.NumberTheory.Padics.PadicIntegers

/-! # Rational isogenies of based root data in nonstandard endoscopy -/

noncomputable section

open scoped TensorProduct

namespace Langlands.Endoscopy.Nonstandard

/-- A finite reduced based root datum, including both integral lattices. -/
structure BasedDatum where
  I : Type*
  X : Type*
  Y : Type*
  [indices : Finite I]
  [charGroup : AddCommGroup X]
  [cocharGroup : AddCommGroup Y]
  [charFree : Module.Free ℤ X]
  [cocharFree : Module.Free ℤ Y]
  [charFinite : Module.Finite ℤ X]
  [cocharFinite : Module.Finite ℤ Y]
  datum : RootDatum I X Y
  [reduced : datum.IsReduced]
  base : datum.Base

attribute [instance] BasedDatum.indices BasedDatum.charGroup BasedDatum.cocharGroup
  BasedDatum.charFree BasedDatum.cocharFree BasedDatum.charFinite BasedDatum.cocharFinite
  BasedDatum.reduced

/-- Rationalization on elements of an integral lattice. -/
def ratMap (L : Type*) [AddCommGroup L] : L →ₗ[ℤ] ℚ ⊗[ℤ] L :=
  TensorProduct.mk ℤ ℚ L 1

namespace BasedDatum

variable (D : BasedDatum)

abbrev XQ := ℚ ⊗[ℤ] D.X
abbrev YQ := ℚ ⊗[ℤ] D.Y

/-- Extend the perfect pairing by linearity in both variables. -/
def pairing : D.XQ →ₗ[ℚ] D.YQ →ₗ[ℚ] ℚ :=
  let f : D.X →ₗ[ℤ] D.Y →ₗ[ℤ] ℚ :=
    ((Algebra.linearMap ℤ ℚ).compRight ℤ).comp D.datum.toLinearMap
  ((LinearMap.liftBaseChangeEquiv ℚ).toLinearMap.restrictScalars ℤ |>.comp f).liftBaseChange ℚ

def simple : Set D.I := D.base.support

def roots (S : Set D.I) : Set D.XQ := (ratMap D.X ∘ D.datum.root) '' S

def coroots (S : Set D.I) : Set D.YQ := (ratMap D.Y ∘ D.datum.coroot) '' S

end BasedDatum

/-- Equality of the sets of lines after transport. Signs and repetitions disappear. -/
def CarriesLines {V W : Type*} [AddCommGroup V] [Module ℚ V] [AddCommGroup W] [Module ℚ W]
    (e : V ≃ₗ[ℚ] W) (s : Set V) (t : Set W) : Prop :=
  (fun x => ℚ ∙ e x) '' s = (fun y => ℚ ∙ y) '' t

/-- Halleck-Dubé, Definition 17.1. -/
structure Isogeny (A B : BasedDatum) where
  pull : B.XQ ≃ₗ[ℚ] A.XQ
  push : A.YQ ≃ₗ[ℚ] B.YQ
  transpose : ∀ x y, A.pairing (pull x) y = B.pairing x (push y)
  roots : CarriesLines pull (B.roots Set.univ) (A.roots Set.univ)
  simpleRoots : CarriesLines pull (B.roots B.simple) (A.roots A.simple)
  coroots : CarriesLines push (A.coroots Set.univ) (B.coroots Set.univ)
  simpleCoroots : CarriesLines push (A.coroots A.simple) (B.coroots B.simple)

namespace Isogeny

variable {A B : BasedDatum} (ψ : Isogeny A B)

def refl (D : BasedDatum) : Isogeny D D where
  pull := LinearEquiv.refl ℚ _
  push := LinearEquiv.refl ℚ _
  transpose _ _ := rfl
  roots := rfl
  simpleRoots := rfl
  coroots := rfl
  simpleCoroots := rfl

/-- Definition 17.3 on the first rational character space. -/
def out12 : Set (A.XQ ≃ₗ[ℚ] A.XQ) :=
  {σ | σ '' Set.range (ratMap A.X) = Set.range (ratMap A.X) ∧
       σ '' A.roots Set.univ = A.roots Set.univ ∧
       σ '' A.roots A.simple = A.roots A.simple ∧
       σ '' (ψ.pull '' Set.range (ratMap B.X)) = ψ.pull '' Set.range (ratMap B.X) ∧
       σ '' (ψ.pull '' B.roots Set.univ) = ψ.pull '' B.roots Set.univ ∧
       σ '' (ψ.pull '' B.roots B.simple) = ψ.pull '' B.roots B.simple}

/-- A simultaneous integral lift, with inverse transpose for the left action on cocharacters. -/
def ActsTogether (a : A.datum.Aut) (b : B.datum.Aut) : Prop :=
  a.indexEquiv '' A.simple = A.simple ∧ b.indexEquiv '' B.simple = B.simple ∧
  (∀ x, a.weightEquiv.baseChange ℤ ℚ _ _ (ψ.pull x) =
    ψ.pull (b.weightEquiv.baseChange ℤ ℚ _ _ x)) ∧
  (∀ y, b.coweightEquiv.symm.baseChange ℤ ℚ _ _ (ψ.push y) =
    ψ.push (a.coweightEquiv.symm.baseChange ℤ ℚ _ _ y))

/-- The compatible pairs embed in the character-only set of Definition 17.3. -/
def Out12Statement (A B : BasedDatum) (ψ : Isogeny A B) : Prop :=
  ∀ (a : A.datum.Aut) (b : B.datum.Aut), ψ.ActsTogether a b →
    a.weightEquiv.baseChange ℤ ℚ _ _ ∈ ψ.out12 ∧
    ∀ (a' : A.datum.Aut) (b' : B.datum.Aut), ψ.ActsTogether a' b' →
      a'.weightEquiv.baseChange ℤ ℚ _ _ = a.weightEquiv.baseChange ℤ ℚ _ _ → a' = a ∧ b' = b

/-- Definition 17.4 at a prime. Compare both lattices inside the first p-adic space. -/
def LatticeCompatible (p : ℕ) [Fact p.Prime] : Prop :=
  Submodule.span ℤ_[p] (Set.range fun x : B.X =>
    (1 : ℚ_[p]) ⊗ₜ[ℚ] ψ.pull (ratMap B.X x)) =
  Submodule.span ℤ_[p] (Set.range fun x : A.X =>
    (1 : ℚ_[p]) ⊗ₜ[ℚ] ratMap A.X x)

end Isogeny

/-- A finite monodromy action on the two integral based data. -/
structure CommonAction {A B : BasedDatum} (ψ : Isogeny A B) (Γ : Type*) [Group Γ] [Finite Γ] where
  first : Γ →* A.datum.Aut
  second : Γ →* B.datum.Aut
  compat : ∀ g, ψ.ActsTogether (first g) (second g)

/-- The two numerical conditions of Definition 2.1 for a supplied finite torus action. -/
def GroupGoodAt {Γ : Type*} [Group Γ] [Finite Γ] (D : BasedDatum) (ρ : Γ →* D.datum.Aut)
    (p : ℕ) : Prop :=
  ¬ p ∣ Nat.card D.datum.weylGroup * Nat.card ((RootPairing.Equiv.weightHom D.datum).comp ρ).range

/-- The combined condition in the setting of a finite monodromy representation at a prime. -/
def CommonAction.GoodAt {A B : BasedDatum} {ψ : Isogeny A B} {Γ : Type*} [Group Γ] [Finite Γ]
    (ρ : CommonAction ψ Γ) (p : ℕ) [Fact p.Prime] : Prop :=
  ψ.LatticeCompatible p ∧ GroupGoodAt A ρ.first p ∧ GroupGoodAt B ρ.second p

end Langlands.Endoscopy.Nonstandard
