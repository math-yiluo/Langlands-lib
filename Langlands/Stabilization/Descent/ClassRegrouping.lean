import Langlands.Stabilization.Descent.TripletDescent

/-! # Summing transferred coefficients over stable classes in MW VI.6.11 -/

noncomputable section

namespace Langlands.Stabilization.Descent

open Coefficient

/-- The finite fibres of the partial correspondence on stable classes
in VI.5.1. The source class need not have a target. -/
structure ClassCorrespondence (S C : Type*) where
  target : S → Option C
  finite : ∀ c, {x | target x = some c}.Finite

namespace ClassCorrespondence

variable {S C A : Type*} (p : ClassCorrespondence S C)

/-- The classes in the finite union attached to `c`. -/
def fibre (c : C) : Finset S := (p.finite c).toFinset

/-- Extend a class function additively to the union in VI.5.1. -/
def fibreSum [AddCommMonoid A] (f : S → A) (c : C) : A :=
  ∑ x ∈ p.fibre c, f x

end ClassCorrespondence

variable {F : Type} [Field F] [NumberField F] {W : Type*} [Group W] [TopologicalSpace W]
  {K C A : Type*} [Fintype K] [AddCommGroup A] [Module ℂ A] {S : K → Type*}

/-- The combination in VI.6.11 for one Levi. The input `t` consists of
the individual distribution terms after transfer, with the direct stable
term used for the maximal datum in the case of the remark in VI.5.4. -/
def weightedClassSum (s : K → LeviSeries F W) (p : ∀ k, ClassCorrespondence (S k) C)
    (t : ∀ k, S k → A) (c : C) : A :=
  ∑ k, (mwCoefficient (s k).B : ℂ) • (p k).fibreSum (t k) c

/-- Regrouping for a fixed Levi, with classwise comparison after summing
over the ambient parameters. Finiteness is required on evaluated stable
terms, without a global finiteness hypothesis on the distribution family. -/
def ClassRegroupingStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {W : Type*} [Group W] [TopologicalSpace W]
    {K C A : Type*} [Fintype K] [AddCommGroup A] [Module ℂ A] {S : K → Type*}
    (s : K → LeviSeries F W) [∀ k, Fintype (s k).Fixed]
    (p : ∀ k, ClassCorrespondence (S k) C) (t : ∀ k, S k → A)
    (I : A →ₗ[ℂ] ℂ) (b : ∀ k, (s k).Fixed → S k → ℂ),
    (∀ k x, Function.HasFiniteSupport (b k x)) →
    (∀ k o, (p k).target o = none → t k o = 0) →
    (∀ k o, ∑ x, (iLevi ((s k).D ((s k).project x)) (s k).E : ℂ) * b k x o = I (t k o)) →
    Function.HasFiniteSupport (fun c => I (weightedClassSum s p t c)) ∧
    (∑ k, (mwCoefficient (s k).B : ℂ) *
      ∑ x, (iLevi ((s k).D ((s k).project x)) (s k).E : ℂ) * ∑ᶠ o, b k x o) =
      ∑ᶠ c, I (weightedClassSum s p t c)

end Langlands.Stabilization.Descent
