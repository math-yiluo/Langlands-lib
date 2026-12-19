import Langlands.Endoscopy.Tempered.WeylRestrictionStatement

noncomputable section

namespace Langlands.Endoscopy.Tempered

open Filter MeasureTheory GenericIntertwining
open scoped _root_.Topology

universe g v t

/-- The commutative square with the inclusion of the induction supported on
the open subgroup. The two Levi actions agree in the given carrier coordinates. -/
def ZeroExtensionCompatibilityStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] (H : Subgroup G) [LocallyCompactSpace H]
    [NonarchimedeanGroup H] (P : Parabolic G) (Q : Parabolic H)
    (w : Lift P P) (u : Lift Q Q) (e : Q.N ≃* P.N),
    IsOpen (H : Set G) → P.P ≤ H → (u.rep : G) = w.rep →
    (∀ y : Q.N, ((y : H) : G) = (e y : G)) →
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
      (∀ C : OpenSubgroup Q.M, ∃ D : OpenSubgroup Q.M, IsCompact (D : Set Q.M) ∧ D ≤ C) →
      K.subgroupOf H ≤ L →
      (∀ a₀ : Q.sections (σ 0), ∃ a : ∀ z, Q.sections (σ z), a 0 = a₀ ∧ Flat Q L σ a) →
    ∀ (p : V ≃ₗ[ℂ] X) (j : ∀ z, (Q.ind (σ z)).IntertwiningMap ((P.ind (π z)).comp H.subtype)),
      (∀ ℓ : SmoothDual (σ 0), ℓ.val.comp p.toLinearMap ∈ smoothVectors (π 0).dual) →
      (∀ z a (h : H), p (P.eval (π z) (j z a) h) = Q.eval (σ z) a h) →
      (∀ z a x, x ∉ H → P.eval (π z) (j z a) x = 0) →
    ∀ (A : (w.act (π 0)).Equiv (π 0)) (B : (u.act (σ 0)).Equiv (σ 0)),
      (∀ v, p (A v) = B (p v)) →
      (w.selfMap (π 0) (R 0) A).toLinearMap ∘ₗ (j 0).toLinearMap =
        (j 0).toLinearMap ∘ₗ (u.selfMap (σ 0) (T 0) B).toLinearMap

end Langlands.Endoscopy.Tempered
