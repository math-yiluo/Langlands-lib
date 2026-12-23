import Langlands.Endoscopy.Cover.Descent

/-! # Transfer factors on a common torus by descent from its root cover -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.Cover
open Langlands.GroupTheory

universe u v w t z r

section
variable {S : Type u} {A : Type v} {E : Type w} {B : Type t} {Z : Type z} {Y : Type r}
    [Group S] [Group A] [Group E] [Group B] [Group Z] [Group Y]
    (R : GroupExtension A E S) (C : GroupExtension A B S) (X : GroupExtension Z Y S)

/-- The prime factor at a torus lift, using an arbitrary lift to the root cover.
`pin` is the pinning pairing, extended by zero off the related regular locus.
Take `ε = 1` for pinning normalization. -/
def primeOnTorus (pin : E → ℂ) (I : Pullback R.rightHom X.rightHom →* ℂˣ)
    (ε : ℂ) (y : Y) : ℂ :=
  let h := R.rightHom_surjective (X.rightHom y)
  ε * (pin h.choose)⁻¹ * (I ⟨(h.choose, y), h.choose_spec⟩ : ℂ)

/-- Root lift independence, central behavior and change of the pairing at a point. -/
def IsPrimeOnTorus (pin : E → ℂ) (I : Pullback R.rightHom X.rightHom →* ℂˣ)
    (lam : Z →* ℂˣ) (ε : ℂ) : Prop :=
  let Δ := primeOnTorus R X pin I ε
  Δ ∈ antiGenuineSpace X lam ∧
  (∀ p : Pullback R.rightHom X.rightHom,
    Δ p.val.2 = ε * (pin p.val.1)⁻¹ * (I p : ℂ)) ∧
  (∀ y, Δ y = 0 ↔ ε = 0 ∨ ∀ e, R.rightHom e = X.rightHom y → pin e = 0) ∧
  ∀ (pin' : E → ℂ) (ε' c : ℂ) (y : Y),
    (∀ e, R.rightHom e = X.rightHom y → pin' e = c * pin e) →
    primeOnTorus R X pin' I ε' y = ε' * c⁻¹ * primeOnTorus R X pin I 1 y

/-- The product of the genuine χ-data character and the ordinary third-factor character. -/
def auxiliaryProduct (χ : E →* ℂˣ) (δ : Y →* ℂˣ) : Pullback R.rightHom X.rightHom →* ℂˣ :=
  χ.comp (pullbackFst _ _) * δ.comp (pullbackSnd _ _)


/-- Toral form of the prime comparison, with both lift formulas and the KS central sign. -/
def IsToralComparison (sign : A →* ℂˣ) (lam : Z →* ℂˣ)
    (I : Pullback R.rightHom C.rightHom →* ℂˣ) (χ : E →* ℂˣ) (δ : Y →* ℂˣ)
    (μ : Pullback C.rightHom X.rightHom →* ℂˣ) : Prop :=
  let β := auxiliaryProduct R X χ δ
  IsComparingCharacter C X sign lam μ ∧ IsComparingCharacter R X sign lam β ∧
  ∀ (pin : E → ℂ), pin ∈ genuineSpace R sign → ∀ ε,
    IsPrimeOnTorus R C pin I sign ε ∧ IsPrimeOnTorus R X pin β lam ε ∧
    ∀ p : Pullback C.rightHom X.rightHom,
      primeOnTorus R X pin β ε p.val.2 = primeOnTorus R C pin I ε p.val.1 * (μ p : ℂ)

end

/-- Form the factor on one cover, then compare it with the factor on an auxiliary
extension. The comparison assumes the character identity on compatible triples. -/
def RootFactorStatement : Prop :=
  DescentStatement.{u,v,w,v,t} → DescentStatement.{u,v,w,z,r} →
  ∀ {S : Type u} {A : Type v} {E : Type w} {B : Type t} {Z : Type z} {Y : Type r}
    [Group S] [Group A] [Group E] [Group B] [Group Z] [Group Y]
    (R : GroupExtension A E S) (C : GroupExtension A B S) (P : GroupExtension Z Y S)
    (sign : A →* ℂˣ) (lam : Z →* ℂˣ),
    (∀ ν, IsComparingCharacter R P sign lam ν →
      ∀ pin, pin ∈ genuineSpace R sign → ∀ ε, IsPrimeOnTorus R P pin ν lam ε) ∧
    ∀ I, IsComparingCharacter R C sign sign I →
    ∀ (χ : E →* ℂˣ) (δ : Y →* ℂˣ) (μ : Pullback C.rightHom P.rightHom →* ℂˣ),
      IsComparingCharacter C P sign lam μ →
      (∀ (p : Pullback R.rightHom C.rightHom) (a : Pullback C.rightHom P.rightHom),
        p.val.2 = a.val.1 → χ p.val.1 * δ a.val.2 = I p * μ a) →
      IsToralComparison R C P sign lam I χ δ μ

end Langlands.Endoscopy.Cover
