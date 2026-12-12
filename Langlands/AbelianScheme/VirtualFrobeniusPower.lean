import Langlands.AbelianScheme.RelativeFrobenius

/-! # Powers of prime-to-\(p\) virtual Frobenius -/

noncomputable section

open CategoryTheory AlgebraicGeometry

universe u

namespace Langlands.AbelianScheme

variable {p : ℕ} [Fact p.Prime] {S : Scheme.{u}}
variable (φ : S ⟶ S)

/-- Successive base changes of an abelian scheme along a fixed endomorphism. -/
def baseChangeIterate (A : AbelianScheme S) : ℕ → AbelianScheme S
  | 0 => A
  | n + 1 => (baseChange φ).obj (baseChangeIterate A n)

variable (hS : (p : Γ(S, ⊤)) = 0) (m : ℕ)
variable (hφ : φ = S.iterateFrobenius Fact.out hS m)

/-- The composite of successive relative Frobenius maps into the iterated
base change. -/
def relativeFrobeniusIterate (A : AbelianScheme S) :
    (n : ℕ) → A ⟶ baseChangeIterate φ A n
  | 0 => 𝟙 A
  | n + 1 => relativeFrobeniusIterate A n ≫
      relativeFrobenius Fact.out hS m hφ (baseChangeIterate φ A n)

local notation "loc" => CoefficientExtension.of (R := PrimeLocalIntegers p)

/-- The prime-local identification with the original abelian scheme obtained
by composing the successive pullbacks of the virtual descent isomorphism. -/
def virtualTwistIterateIso {A : AbelianScheme S}
    (e : loc ((baseChange φ).obj A) ≅ loc A) :
    (n : ℕ) → loc (baseChangeIterate φ A n) ≅ loc A
  | 0 => Iso.refl _
  | n + 1 => ((primeToPBaseChange p φ).mapIso (virtualTwistIterateIso e n)).trans e

/-- Virtual Frobenius in the prime-local endomorphism ring. -/
def virtualFrobeniusP {A : AbelianScheme S} (e : loc ((baseChange φ).obj A) ≅ loc A) :
    EndP p A :=
  End.of (compP p A ((baseChange φ).obj A) A
    (homToHomP p (relativeFrobenius Fact.out hS m hφ A)) e.hom)

set_option backward.isDefEq.respectTransparency false in
/-- The \(n\)-th power of virtual Frobenius is iterated relative Frobenius
followed by the \(n\)-fold prime-local twist identification. -/
theorem virtualFrobeniusP_pow_asHom {A : AbelianScheme S}
    (e : loc ((baseChange φ).obj A) ≅ loc A) (n : ℕ) :
    ((virtualFrobeniusP φ hS m hφ e) ^ n).asHom =
      compP p A (baseChangeIterate φ A n) A
        (homToHomP p (relativeFrobeniusIterate φ hS m hφ A n))
        (virtualTwistIterateIso φ e n).hom := by
  induction n with
  | zero =>
    change idP p A = compP p A A A (homToHomP p (𝟙 A)) (idP p A)
    rw [homToHomP_id, idP_compP]
  | succ n ih =>
    let X := baseChangeIterate φ A n
    let r := homToHomP p (relativeFrobeniusIterate φ hS m hφ A n)
    let u := (virtualTwistIterateIso φ e n).hom
    let fX := homToHomP p (relativeFrobenius Fact.out hS m hφ X)
    let fA := homToHomP p (relativeFrobenius Fact.out hS m hφ A)
    let B := (baseChange φ).obj A
    let BX := (baseChange φ).obj X
    let u' := baseChangeHomP p φ u
    have h : compP p X A B u fA = compP p X BX B fX u' :=
      relativeFrobenius_naturalityP Fact.out hS m hφ p u
    rw [pow_succ', endP_mul, ih]
    change compP p A A A (compP p A X A r u) (compP p A B A fA e.hom) =
      compP p A BX A
        (homToHomP p (relativeFrobeniusIterate φ hS m hφ A n ≫
          relativeFrobenius Fact.out hS m hφ X))
        (compP p BX B A u' e.hom)
    rw [← compP_homToHomP]
    change compP p A A A (compP p A X A r u) (compP p A B A fA e.hom) =
      compP p A BX A (compP p A X BX r fX) (compP p BX B A u' e.hom)
    rw [compP_assoc p r u, ← compP_assoc p u fA, h,
      compP_assoc p fX u', compP_assoc p r fX]

end Langlands.AbelianScheme
