import Langlands.Endoscopy.GenericIntertwining.WeylStepIntegral
import Langlands.Endoscopy.GenericIntertwining.Equations

noncomputable section

namespace Langlands.Endoscopy.Tempered

open Filter MeasureTheory GenericIntertwining
open scoped _root_.Topology

universe g h v t

section
variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {V : Type v} [AddCommGroup V] [Module ℂ V]
    {P : Parabolic G} (w : Lift P P)

/-- The analytic data on one line of induction, with the measure of the
unnormalized integral and the scalar used to normalize it kept separate. -/
structure WeylLine [MeasurableSpace (WeylQuotient P.N P.N w.rep)]
    (μ : Measure (WeylQuotient P.N P.N w.rep))
    (π : ℂ → Representation ℂ P.M V)
    (R : ∀ z, (P.ind (π z)).IntertwiningMap (P.ind (w.act (π z))))
    (K : Subgroup G) (s : ℂ) (S : Set ℂ) (r : ℂ → ℂ) : Prop where
  integral : ∀ᶠ z in 𝓝[≠] s, ∀ (f : P.sections (π z)) (x : G),
    HasWeylIntegral (π z) P.N P.N w.rep μ (P.eval (π z) f) x
      (r z • P.eval (w.act (π z)) (R z f) x)
  smooth : ∀ (ℓ : SmoothDual (π 0)), ∀ᶠ z in 𝓝[≠] s, ℓ.val ∈ smoothVectors (π z).dual
  regular : ∀ f : ∀ z, P.sections (π z), Flat P K π f → ∀ (x : G) (ℓ : SmoothDual (π 0)),
    let a := fun z => ℓ.val (P.eval (w.act (π z)) (R z (f z)) x)
    MeromorphicOn a S ∧ ContinuousAt a 0

end

/-- Compare sections along one coset. This includes projection to a Levi
summand on the identity component and vanishing on a disjoint coset. -/
def WeylRestrictionStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {H : Type h} [Group H] [TopologicalSpace H]
    [LocallyCompactSpace H] [NonarchimedeanGroup H]
    (P : Parabolic G) (Q : Parabolic H) (w : Lift P P) (u : Lift Q Q)
    (ι : H →* G) (e : Q.N ≃* P.N), ι u.rep = w.rep →
    (∀ y : Q.N, ι y = (e y : G)) →
    ∀ [MeasurableSpace (WeylQuotient P.N P.N w.rep)]
      [MeasurableSpace (WeylQuotient Q.N Q.N u.rep)]
      (μ : Measure (WeylQuotient P.N P.N w.rep))
      (ν : Measure (WeylQuotient Q.N Q.N u.rep))
      (q : WeylQuotient Q.N Q.N u.rep ≃ᵐ WeylQuotient P.N P.N w.rep),
      ν.map q = μ → (∀ y : Q.N, q (Quotient.mk _ y) = Quotient.mk _ (e y)) →
    ∀ {V : Type v} [AddCommGroup V] [Module ℂ V] {X : Type t} [AddCommGroup X] [Module ℂ X]
      (π : ℂ → Representation ℂ P.M V) (σ : ℂ → Representation ℂ Q.M X)
      (R : ∀ z, (P.ind (π z)).IntertwiningMap (P.ind (w.act (π z))))
      (T : ∀ z, (Q.ind (σ z)).IntertwiningMap (Q.ind (u.act (σ z))))
      (K : Subgroup G) (L : Subgroup H) (s : ℂ) (S : Set ℂ) (r : ℂ → ℂ),
      IsPreconnected S → s ∈ S → 0 ∈ S → (∀ᶠ z in 𝓝[≠] s, r z ≠ 0) →
      WeylLine w μ π R K s S r → WeylLine u ν σ T L s S r →
      IsSmooth (σ 0) →
      (∀ A : OpenSubgroup Q.M, ∃ B : OpenSubgroup Q.M, IsCompact (B : Set Q.M) ∧ B ≤ A) →
    ∀ (p : V →ₗ[ℂ] X), (∀ ℓ : SmoothDual (σ 0), ℓ.val.comp p ∈ smoothVectors (π 0).dual) →
    ∀ (f : ∀ z, P.sections (π z)) (a : ∀ z, Q.sections (σ z)) (x : G) (b : H),
      Flat P K π f → Flat Q L σ a →
      (∀ᶠ z in 𝓝[≠] s, ∀ y, p (P.eval (π z) (f z) (ι y * x)) = Q.eval (σ z) (a z) (y * b)) →
      p (P.eval (w.act (π 0)) (R 0 (f 0)) x) = Q.eval (u.act (σ 0)) (T 0 (a 0)) b ∧
      ∀ (A : (w.act (π 0)).Equiv (π 0)) (B : (u.act (σ 0)).Equiv (σ 0))
        (p' : V →ₗ[ℂ] X), p'.comp A.toLinearMap = B.toLinearMap.comp p →
        p' (P.eval (π 0) (w.selfMap (π 0) (R 0) A (f 0)) x) =
          Q.eval (σ 0) (u.selfMap (σ 0) (T 0) B (a 0)) b

end Langlands.Endoscopy.Tempered
