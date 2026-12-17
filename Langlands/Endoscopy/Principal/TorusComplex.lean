import Mathlib.Algebra.Group.PUnit
import Mathlib.Basic.Complex.Basic
import Mathlib.GroupTheory.GroupAction.ConjAct
import Mathlib.Topology.LocallyConstant.Basic

/-! # Two-term complexes in the principal twisted transfer factor -/

namespace Langlands.Endoscopy.Principal

/-- Equivariant complex `A → B` in degrees zero and one, with a regularity
condition on group 1-cochains in `A`. -/
structure TorusComplex (Γ A B : Type*) [Group Γ] [CommGroup A] [CommGroup B] where
  act₀ : Γ →* MulAut A
  act₁ : Γ →* MulAut B
  d : A →* B
  equivariant : ∀ σ x, d (act₀ σ x) = act₁ σ (d x)
  regular : (Γ → A) → Prop

namespace TorusComplex

variable {Γ A B A' B' : Type*} [Group Γ] [CommGroup A] [CommGroup B]
  [CommGroup A'] [CommGroup B']

/-- A total 1-cocycle `(a,b)`, with `d a = ∂ b` in multiplicative notation. -/
def IsCycle (C : TorusComplex Γ A B) (x : (Γ → A) × B) : Prop :=
  C.regular x.1 ∧ (∀ σ τ, x.1 (σ * τ) = x.1 σ * C.act₀ σ (x.1 τ)) ∧
    ∀ σ, C.d (x.1 σ) = x.2⁻¹ * C.act₁ σ x.2

/-- Change of representative by a total 0-cochain. -/
def boundary (C : TorusComplex Γ A B) (u : A) : (Γ → A) × B :=
  (fun σ => u⁻¹ * C.act₀ σ u, C.d u)

/-- The point map `1 - θ`. -/
def oneSub (θ : MulAut A) : A →* A where
  toFun x := x * (θ x)⁻¹
  map_one' := by simp
  map_mul' x y := by simp [mul_assoc, mul_comm, mul_left_comm]

/-- Both the simply connected to ambient map and the dual to adjoint map
have differential the composite of `1 - θ` with an equivariant homomorphism. -/
def twisted (a : Γ →* MulAut A) (b : Γ →* MulAut B) (θ : MulAut A) (π : A →* B)
    (hθ : ∀ σ x, θ (a σ x) = a σ (θ x)) (hπ : ∀ σ x, π (a σ x) = b σ (π x))
    (regular : (Γ → A) → Prop) : TorusComplex Γ A B where
  act₀ := a
  act₁ := b
  d := π.comp (oneSub θ)
  equivariant σ x := by
    change π (a σ x * (θ (a σ x))⁻¹) = b σ (π (x * (θ x)⁻¹))
    rw [hθ, ← map_inv, ← map_mul, hπ]
  regular := regular

/-- An equivariant map in both degrees, commuting with the differential. -/
structure Map (C : TorusComplex Γ A B) (C' : TorusComplex Γ A' B') where
  f₀ : A →* A'
  f₁ : B →* B'
  eq₀ : ∀ σ a, f₀ (C.act₀ σ a) = C'.act₀ σ (f₀ a)
  eq₁ : ∀ σ b, f₁ (C.act₁ σ b) = C'.act₁ σ (f₁ b)
  comm : ∀ x, f₁ (C.d x) = C'.d (f₀ x)
  regular : ∀ a, C.regular a → C'.regular (f₀ ∘ a)

variable {C : TorusComplex Γ A B} {C' : TorusComplex Γ A' B'}

/-- The induced map on pairs of cochains. -/
def Map.push (f : C.Map C') (x : (Γ → A) × B) : (Γ → A') × B' := (f.f₀ ∘ x.1, f.f₁ x.2)

theorem Map.cycle (f : C.Map C') {x} (h : C.IsCycle x) : C'.IsCycle (f.push x) := by
  refine ⟨f.regular _ h.1, fun σ τ => ?_, fun σ => ?_⟩
  · simp only [push, Function.comp_apply, h.2.1, map_mul, f.eq₀]
  · simp only [push, Function.comp_apply, ← f.comm, h.2.2, map_mul, map_inv, f.eq₁]

theorem Map.boundary (f : C.Map C') (u : A) :
    f.push (C.boundary u) = C'.boundary (f.f₀ u) := by
  simp only [push, TorusComplex.boundary, Function.comp_def, map_mul, map_inv, f.eq₀, f.comm]

variable [TopologicalSpace Γ]

/-- `[1 → D]` for geometric points of the abelian quotient. -/
def points (b : Γ →* MulAut B') : TorusComplex Γ PUnit.{1} B' where
  act₀ := 1
  act₁ := b
  d := 1
  equivariant := by simp
  regular := IsLocallyConstant

/-- Projection by a quotient killing the image of the differential. -/
def projection (C : TorusComplex Γ A B) (b : Γ →* MulAut B') (q : B →* B')
    (hq : ∀ σ x, q (C.act₁ σ x) = b σ (q x)) (hd : ∀ x, q (C.d x) = 1) :
    C.Map (points b) where
  f₀ := 1
  f₁ := q
  eq₀ _ _ := Subsingleton.elim _ _
  eq₁ := hq
  comm := hd
  regular _ _ := IsLocallyConstant.const _

variable [TopologicalSpace A']

/-- `[Z(Ĝ) → 1]` for continuous Weil cocycles. -/
def parameters (a : Γ →* MulAut A') : TorusComplex Γ A' PUnit.{1} where
  act₀ := a
  act₁ := 1
  d := 1
  equivariant _ _ := Subsingleton.elim _ _
  regular := Continuous

/-- Dual complex map from a subgroup killed by the differential. -/
def inclusion (C : TorusComplex Γ A B) (a : Γ →* MulAut A') (i : A' →* A)
    (hi : ∀ σ x, i (a σ x) = C.act₀ σ (i x)) (hd : ∀ x, C.d (i x) = 1)
    (hc : ∀ f : Γ → A', Continuous f → C.regular (i ∘ f)) : (parameters a).Map C where
  f₀ := i
  f₁ := 1
  eq₀ := hi
  eq₁ := by simp
  comm x := (hd x).symm
  regular := hc

variable {W : Type*} [Group W]

/-- Pairing on representatives of degree-one hypercohomology. Values off
cycles are unused. The laws require bilinearity and descent on cycles only. -/
structure Pairing (X : TorusComplex Γ A B) (Y : TorusComplex W A' B') where
  pair : ((Γ → A) × B) → ((W → A') × B') → ℂˣ
  mul_left : ∀ x x' y, X.IsCycle x → X.IsCycle x' → X.IsCycle (x * x') → Y.IsCycle y →
    pair (x * x') y = pair x y * pair x' y
  mul_right : ∀ x y y', X.IsCycle x → Y.IsCycle y → Y.IsCycle y' → Y.IsCycle (y * y') →
    pair x (y * y') = pair x y * pair x y'
  change_left : ∀ x y u, X.IsCycle x → Y.IsCycle y → X.IsCycle (x * X.boundary u) →
    pair (x * X.boundary u) y = pair x y
  change_right : ∀ x y u, X.IsCycle x → Y.IsCycle y → Y.IsCycle (y * Y.boundary u) →
    pair x (y * Y.boundary u) = pair x y

/-- Adjointness for a given map and its supplied dual map, prior to any
identification of a torus pairing with a character. -/
def Natural {U V U' V' : Type*} [CommGroup U] [CommGroup V] [CommGroup U'] [CommGroup V']
    {Y : TorusComplex W U V} {Y' : TorusComplex W U' V'}
    (p : C.Map C') (i : Y'.Map Y) (P : Pairing C Y) (Q : Pairing C' Y') : Prop :=
  ∀ x y, C.IsCycle x → Y'.IsCycle y → P.pair x (i.push y) = Q.pair (p.push x) y

end TorusComplex
end Langlands.Endoscopy.Principal
