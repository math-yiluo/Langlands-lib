import Langlands.Endoscopy.Tempered.WeylRestrictionStatement
import Langlands.BaseChange.TwistedCharacter.Exactness

noncomputable section

namespace Langlands.Endoscopy.Tempered

open Filter MeasureTheory GenericIntertwining BaseChange
open scoped _root_.Topology

universe g v i

/-- A diagonal block in connected induction. A summand exchanged with another
has zero diagonal even when the full operator is an isomorphism. -/
def diagonalSelfMap {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {P : Parabolic G} (w : Lift P P)
    {V : Type v} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ P.M V)
    (R : (P.ind π).IntertwiningMap (P.ind (w.act π)))
    (B : Option ((w.act π).Equiv π)) : Module.End ℂ (P.sections π) :=
  B.elim 0 fun b => (w.selfMap π R b).toLinearMap

/-- Restriction to a subgroup meeting every parabolic coset. Compute the
diagonal of the actual induced operator from that of the paired Levi map. -/
def InducedDiagonalStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [T2Space G] (H : Subgroup G) [LocallyCompactSpace H]
    [NonarchimedeanGroup H] [TotallyDisconnectedSpace H] [MeasurableSpace H] [BorelSpace H]
    (μH : Measure H) [μH.IsHaarMeasure] (P : Parabolic G) (Q : Parabolic H)
    (w : Lift P P) (u : Lift Q Q) (e : Q.N ≃* P.N),
    IsOpen (H : Set G) → (∀ x : G, ∃ a : P.P, ∃ b : H, x = (a : G) * b) →
    (u.rep : G) = w.rep → (∀ y : Q.N, ((y : H) : G) = (e y : G)) →
    ∀ [MeasurableSpace (WeylQuotient P.N P.N w.rep)]
      [MeasurableSpace (WeylQuotient Q.N Q.N u.rep)]
      (μ : Measure (WeylQuotient P.N P.N w.rep))
      (ν : Measure (WeylQuotient Q.N Q.N u.rep))
      (q : WeylQuotient Q.N Q.N u.rep ≃ᵐ WeylQuotient P.N P.N w.rep),
      ν.map q = μ → (∀ y : Q.N, q (Quotient.mk _ y) = Quotient.mk _ (e y)) →
    ∀ {V : Type v} [AddCommGroup V] [Module ℂ V] {I : Type i} [Fintype I]
      {X : I → Type v} [∀ d, AddCommGroup (X d)] [∀ d, Module ℂ (X d)]
      (π : ℂ → Representation ℂ P.M V) (σ : ∀ d, ℂ → Representation ℂ Q.M (X d))
      (R : ∀ z, (P.ind (π z)).IntertwiningMap (P.ind (w.act (π z))))
      (T : ∀ d z, (Q.ind (σ d z)).IntertwiningMap (Q.ind (u.act (σ d z))))
      (K : Subgroup G) (L : Subgroup H) (s : ℂ) (S : Set ℂ) (r : ℂ → ℂ),
      IsPreconnected S → s ∈ S → 0 ∈ S → (∀ᶠ z in 𝓝[≠] s, r z ≠ 0) →
      WeylLine w μ π R K s S r → (∀ d, WeylLine u ν (σ d) (T d) L s S r) →
      (∀ d, IsSmooth (σ d 0)) →
      (∀ C : OpenSubgroup Q.M, ∃ D : OpenSubgroup Q.M, IsCompact (D : Set Q.M) ∧ D ≤ C) →
      K ≤ H → K.subgroupOf H ≤ L →
      (∀ d (a₀ : Q.sections (σ d 0)), ∃ a : ∀ z, Q.sections (σ d z),
        a 0 = a₀ ∧ Flat Q L (σ d) a) →
    ∀ (inc : ∀ d, X d →ₗ[ℂ] V) (proj : ∀ d, V →ₗ[ℂ] X d)
      (j : ∀ d z, (Q.ind (σ d z)).IntertwiningMap ((P.ind (π z)).comp H.subtype))
      (k : ∀ d, Representation.IntertwiningMap ((P.ind (π 0)).comp H.subtype) (Q.ind (σ d 0))),
      (∑ d, inc d ∘ₗ proj d) = LinearMap.id →
      (∀ d x, proj d (inc d x) = x) →
      (∀ d b, d ≠ b → ∀ x, proj b (inc d x) = 0) →
      (∀ d (ℓ : SmoothDual (σ d 0)), ℓ.val.comp (proj d) ∈ smoothVectors (π 0).dual) →
      (∀ d z a (h : H), P.eval (π z) (j d z a) h = inc d (Q.eval (σ d z) a h)) →
      (∀ d f (h : H), Q.eval (σ d 0) (k d f) h = proj d (P.eval (π 0) f h)) →
    ∀ (A : (w.act (π 0)).Equiv (π 0)) (B : ∀ d, Option ((u.act (σ d 0)).Equiv (σ d 0))),
      (∀ d, proj d ∘ₗ A.toLinearMap ∘ₗ inc d = (B d).elim 0 fun b => b.toLinearMap) →
      let F := (w.selfMap (π 0) (R 0) A).toLinearMap
      let C := fun d => diagonalSelfMap u (σ d 0) (T d 0) (B d)
      (∀ d, (k d).toLinearMap ∘ₗ F ∘ₗ (j d 0).toLinearMap = C d) ∧
      ∀ (hπ : IsAdmissible ((P.ind (π 0)).comp H.subtype))
        (hσ : ∀ d, IsAdmissible (Q.ind (σ d 0))),
        twistedDistribution μH ((P.ind (π 0)).comp H.subtype) hπ F =
          ∑ d, twistedDistribution μH (Q.ind (σ d 0)) (hσ d) (C d)

end Langlands.Endoscopy.Tempered
