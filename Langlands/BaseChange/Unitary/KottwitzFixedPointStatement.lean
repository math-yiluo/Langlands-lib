import Langlands.BaseChange.Unitary.KottwitzFixedCosetsStatement
import Langlands.TraceFormula.TwistedOrbital
import Mathlib.GroupTheory.GroupAction.SubMulAction

/-! Kottwitz's correspondence in the setting of a group with an automorphism. -/

namespace Langlands.BaseChange.Unitary

open Langlands.TraceFormula

universe u

variable {A : Type u} [Group A]

/-- The twisting power and the two Bézout coefficients at degree `l`. -/
structure KottwitzTwist (l : ℕ) where
  j : ℤ
  a : ℤ
  b : ℤ
  bezout : b * l - a * j = 1

namespace KottwitzLevel

variable (D : KottwitzLevel A)

/-- The twisting automorphism `θ` of `G_E`, obtained by restricting `σ^j`. -/
def theta (t : KottwitzTwist D.l) : MulAut D.GE :=
  restrictAut (D.σ ^ t.j) D.GE fun x => by
    change (D.σ ^ D.l) ((D.σ ^ t.j) x) = (D.σ ^ t.j) x ↔ (D.σ ^ D.l) x = x
    rw [← MulAut.mul_apply, (((Commute.refl D.σ).pow_left D.l).zpow_right t.j).eq, MulAut.mul_apply,
      (D.σ ^ t.j).injective.eq_iff]

@[simp] theorem theta_apply (t : KottwitzTwist D.l) (x : D.GE) :
    (D.theta t x : A) = (D.σ ^ t.j) x := rfl

/-- The ordered cyclic norm `δ θ(δ) ⋯ θ^(l-1)(δ)`. -/
def norm (t : KottwitzTwist D.l) (δ : D.GE) : D.GE :=
  ((List.range D.l).map fun n => (D.theta t ^ n) δ).prod

/-- A witness to the correspondence satisfies Kottwitz's equations (A′) and (B′). -/
def correspondsThrough (t : KottwitzTwist D.l) (γ : D.G) (δ : D.GE) (c : A) : Prop :=
  (γ : A) ^ t.a = c⁻¹ * (D.σ ^ D.l) c ∧
  (δ : A) = c * (γ : A) ^ t.b * (D.σ ^ t.j) c⁻¹

/-- Kottwitz's relation between elements of `G` and `G_E`. -/
def corresponds (t : KottwitzTwist D.l) (γ : D.G) (δ : D.GE) : Prop :=
  ∃ c : A, D.correspondsThrough t γ δ c

end KottwitzLevel

section Conjugacy

variable {H : Type u} [Group H] (θ : H →* H) (δ : H) (K : Subgroup H)

/-- The left cosets having a representative `x` with `x⁻¹ δ θ(x) ∈ K`,
with the left action of the twisted centralizer. If `θ(K) ⊆ K`, these are
the fixed points of the induced map `xK ↦ δ θ(x) K`. -/
def twistedFixedCosets : SubMulAction (twistedCentralizer θ δ) (H ⧸ K) where
  carrier := {q | ∃ x : H, QuotientGroup.mk x = q ∧ twistedConj θ x δ ∈ K}
  smul_mem' h q := by
    rintro ⟨x, rfl, hx⟩
    exact ⟨(h : H) * x, rfl, by simpa only [twistedConj_apply, twistedConj_left_mul] using hx⟩

/-- The quotient relation on elements whose twisted action fixes a coset. -/
def fixedCosetConjugacy (θ : H →* H) (K : Subgroup H) :
    Setoid {δ : H // Nonempty (twistedFixedCosets θ δ K)} where
  r δ δ' := IsTwistedConjugate ⊤ θ δ.val δ'.val
  iseqv := by
    constructor
    · intro δ
      exact ⟨1, Subgroup.mem_top _, twistedConj_one θ _⟩
    · rintro δ δ' ⟨x, _, hx⟩
      refine ⟨x⁻¹, Subgroup.mem_top _, ?_⟩
      change twistedConj θ x δ.val = δ'.val at hx
      change twistedConj θ x⁻¹ δ'.val = δ.val
      rw [← hx, twistedConj_mul, mul_inv_cancel, twistedConj_one]
    · rintro δ δ' δ'' ⟨x, _, hx⟩ ⟨y, _, hy⟩
      refine ⟨x * y, Subgroup.mem_top _, ?_⟩
      change twistedConj θ x δ.val = δ'.val at hx
      change twistedConj θ y δ'.val = δ''.val at hy
      change twistedConj θ (x * y) δ.val = δ''.val
      rwa [← twistedConj_mul, hx]

end Conjugacy

namespace KottwitzLevel

variable (D : KottwitzLevel A) (t : KottwitzTwist D.l)

abbrev ordinaryFixedCosets (γ : D.G) := twistedFixedCosets (MonoidHom.id D.G) γ D.K

abbrev twistedCosets (δ : D.GE) := twistedFixedCosets (D.theta t).toMonoidHom δ D.KE

abbrev ordinaryCentralizer (γ : D.G) := twistedCentralizer (MonoidHom.id D.G) γ

abbrev centralizer (δ : D.GE) := twistedCentralizer (D.theta t).toMonoidHom δ

/-- Translation of fixed cosets and conjugation of their centralizers by the witness. -/
def fixedPointTransport (γ : D.G) (δ : D.GE) (c : A) : Prop :=
  ∃ (e : D.ordinaryFixedCosets γ ≃ D.twistedCosets t δ)
    (f : D.ordinaryCentralizer γ ≃* D.centralizer t δ),
    (∀ x, cosetEmbedding D.KL D.GE (e x).val = c • cosetEmbedding D.KL D.G x.val) ∧
    (∀ h, ((f h : D.GE) : A) = c * ((h : D.G) : A) * c⁻¹) ∧
    (∀ h x, e (h • x) = f h • e x)

end KottwitzLevel

namespace KottwitzLevel

variable (D : KottwitzLevel A) (t : KottwitzTwist D.l)

/-- The norm formula and equivariant transport for each witness. -/
def normAndTransport : Prop :=
  ∀ γ δ c, D.correspondsThrough t γ δ c →
    (D.norm t δ : A) = c * (γ : A) * c⁻¹ ∧ D.fixedPointTransport t γ δ c

/-- The relation is single-valued on both sides up to the appropriate conjugacy
and descends under both conjugations. -/
def correspondenceRespectsConjugacy : Prop :=
  (∀ γ δ δ', D.corresponds t γ δ → D.corresponds t γ δ' →
    IsTwistedConjugate ⊤ (D.theta t).toMonoidHom δ δ') ∧
  (∀ γ γ' δ, D.corresponds t γ δ → D.corresponds t γ' δ →
    IsTwistedConjugate ⊤ (MonoidHom.id D.G) γ γ') ∧
  (∀ γ δ x, D.corresponds t (twistedConj (MonoidHom.id D.G) x γ) δ ↔ D.corresponds t γ δ) ∧
  (∀ γ δ x, D.corresponds t γ (twistedConj (D.theta t).toMonoidHom x δ) ↔
    D.corresponds t γ δ)

/-- Existence in both directions for elements with a fixed coset. -/
def correspondenceExistsOnFixedCosets : Prop :=
  (∀ γ, Nonempty (D.ordinaryFixedCosets γ) → ∃ δ, D.corresponds t γ δ) ∧
  (∀ δ, Nonempty (D.twistedCosets t δ) → ∃ γ, D.corresponds t γ δ)

/-- The correspondence induces a bijection on the two quotients of the elements
with fixed cosets, by ordinary and twisted conjugacy respectively. -/
def correspondenceClassBijection : Prop :=
  ∃ e : Quotient (fixedCosetConjugacy (MonoidHom.id D.G) D.K) ≃
      Quotient (fixedCosetConjugacy (D.theta t).toMonoidHom D.KE),
    ∀ γ δ, e (Quotient.mk _ γ) = Quotient.mk _ δ ↔ D.corresponds t γ.val δ.val

end KottwitzLevel

/-- Kottwitz's norm, equivariant fixed-point transport, and bijection on classes with fixed cosets. -/
def KottwitzFixedPointStatement : Prop :=
  ∀ {A : Type u} [Group A] (D : KottwitzLevel A) (t : KottwitzTwist D.l),
    D.normAndTransport t ∧ D.correspondenceRespectsConjugacy t ∧
      D.correspondenceExistsOnFixedCosets t ∧ D.correspondenceClassBijection t

end Langlands.BaseChange.Unitary
