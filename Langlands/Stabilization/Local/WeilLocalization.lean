import Langlands.ClassFieldTheory.Global.AbsoluteLocalWeilMap

/-! # Localization of the two-term Weil classes of X.7.5 -/

noncomputable section
namespace Langlands.Stabilization.Local.WeilLocalization

open NumberField ClassFieldTheory.Global
open Langlands.Global.AdelicFunctoriality Langlands.Global.CompletionPadic

universe u v w t

/-- A two-term complex of multiplicative abelian groups with action through Γ. -/
structure Terms (Γ : Type u) [Group Γ] (A : Type v) [CommGroup A]
    (B : Type w) [CommGroup B] where
  first : Γ →* MulAut A
  second : Γ →* MulAut B
  d : A →* B
  equivariant : ∀ g a, d (first g a) = second g (d a)

variable {Γ : Type u} [Group Γ] {A : Type v} [CommGroup A] [TopologicalSpace A]
  {B : Type w} [CommGroup B] (D : Terms Γ A B)
  {W : Type t} [Group W] [TopologicalSpace W] (q : W →* Γ)

/-- Right-action convention of I.1.12. -/
structure Cocycle where
  f : W → A
  continuous : Continuous f
  law : ∀ x y, f (x * y) = f x * D.first (q x) (f y)
  b : B
  compat : ∀ x, D.second (q x) b = b * D.d (f x)

variable {D q}

def Equivalent (x y : Cocycle D q) : Prop :=
  ∃ a : A, y.b = x.b * D.d a ∧ ∀ g, y.f g = a⁻¹ * x.f g * D.first (q g) a

variable (D q)

def classes : Setoid (Cocycle D q) where
  r := Equivalent
  iseqv := by
    constructor
    · exact fun x => ⟨1, by simp, fun g => by simp⟩
    · rintro x y ⟨a, ha, h⟩
      refine ⟨a⁻¹, by rw [ha, map_inv, mul_inv_cancel_right], fun g => ?_⟩
      rw [h, inv_inv, map_inv, ← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul,
        mul_inv_cancel_right]
    · rintro x y z ⟨a, ha, h⟩ ⟨a', ha', h'⟩
      refine ⟨a * a', by rw [ha', ha, map_mul, mul_assoc], fun g => ?_⟩
      rw [h', h, mul_inv_rev, map_mul]
      ac_rfl

/-- The set of equivalence classes of continuous cocycle pairs. -/
abbrev H10 := Quotient (classes D q)

variable {D q}

/-- The restriction to the splitting kernel is a continuous homomorphism. -/
def Cocycle.restrict (x : Cocycle D q) : q.ker →ₜ* A where
  toFun g := x.f g.val
  map_one' := by
    have h := x.law 1 1
    rw [map_one, map_one, MulAut.one_apply, one_mul] at h
    exact (mul_left_cancel (a := x.f 1) (by rw [mul_one]; exact h.symm))
  map_mul' g h := by
    change x.f (g.val * h.val) = _
    rw [x.law, MonoidHom.mem_ker.mp g.property, map_one, MulAut.one_apply]
  continuous_toFun := x.continuous.comp continuous_subtype_val

def character : H10 D q → (q.ker →ₜ* A) :=
  Quotient.lift Cocycle.restrict (by
    rintro x y ⟨a, _, h⟩
    ext g
    change x.f g.val = y.f g.val
    rw [h, MonoidHom.mem_ker.mp g.property, map_one, MulAut.one_apply,
      mul_comm a⁻¹, mul_assoc, inv_mul_cancel, mul_one])

variable {L : Type*} [Group L] [TopologicalSpace L] (j : L →ₜ* W)

def Cocycle.pull (x : Cocycle D q) : Cocycle D (q.comp j.toMonoidHom) where
  f := x.f ∘ j
  continuous := x.continuous.comp j.continuous
  law a b := by simp only [Function.comp_apply, map_mul, x.law]; rfl
  b := x.b
  compat g := x.compat (j g)

def localize : H10 D q → H10 D (q.comp j.toMonoidHom) :=
  Quotient.map (Cocycle.pull j) (by
    rintro x y ⟨a, hb, h⟩
    exact ⟨a, hb, fun g => h (j g)⟩)

variable {c : FundamentalClass.ClassFamily.{u}} {F : Type u} [Field F] [NumberField F]
  {Ω : Type u} [Field Ω] [Algebra F Ω] {h : FundamentalClass.Restriction c}

/-- Galois projection at the finite layer E of the global Weil system. -/
def projection (S : WeilMapSystem c F Ω h) (E : FiniteGaloisIntermediateField F Ω) :
    S.WeilGroup →* (E ≃ₐ[F] E) := (RelativeWeilGroup.projection c F E).comp (S.levelHom E)

/-- At a finite place with one place above it, localization and the restricted
character together separate global classes. -/
def Statement : Prop :=
  ∀ {c : FundamentalClass.ClassFamily.{u}} {F : Type u} [Field F] [NumberField F]
    {Ω : Type u} [Field Ω] [Algebra F Ω] [IsAlgClosure F Ω] {h : FundamentalClass.Restriction c}
    (S : WeilMapSystem c F Ω h) (E : FiniteGaloisIntermediateField F Ω)
    (p : Langlands.Global.FinitePlace F), Subsingleton (FinitePlacesAbove E p) →
    ∀ j : Weil.Local.localWeilGroup (padicField p) →ₜ* S.WeilGroup, S.IsLocalWeilMap p j →
      Function.Surjective ((projection S E).comp j.toMonoidHom) ∧
      ∀ {A : Type v} [CommGroup A] [TopologicalSpace A] {B : Type w} [CommGroup B]
        (D : Terms (E ≃ₐ[F] E) A B),
        Function.Injective (fun x : H10 D (projection S E) => (localize j x, character x)) ∧
        ∀ X : Set (H10 D (projection S E)),
          X.Finite ↔ (localize j '' X).Finite ∧ (character '' X).Finite

end Langlands.Stabilization.Local.WeilLocalization
