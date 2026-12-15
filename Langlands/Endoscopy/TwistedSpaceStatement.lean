import Langlands.Endoscopy.TwistedSpace
import Langlands.TraceFormula.TwistedOrbital
import Langlands.Analysis.Local.QuotientMeasureEquiv

/-! # Change of base point and comparison of orbital integrals in a left chart -/

noncomputable section

namespace Langlands.Endoscopy.TwistedSpace

open MeasureTheory QuotientIntegration TraceFormula

universe u v

/-- Left change of origin, conjugation and the full centralizer in coordinates. -/
def ChartStatement : Prop :=
  ∀ {G : Type u} {X : Type v} [Group G] (B : TwistedSpace G X) (δ : X),
    (∀ g : G, B.right δ g = B.left (B.ad δ g) δ) ∧
    (∀ a : G, B.ad (B.left a δ) = (B.ad δ).trans (MulAut.conj a)) ∧
    (∀ a b : G, B.chart (B.left a δ) b = B.chart δ (b * a)) ∧
    (∀ a x : G, B.conj x (B.chart δ a) = B.chart δ (twistedConj (B.ad δ) x a)) ∧
    (∀ (H : Subgroup G) (a b : G), B.IsConjugate H (B.chart δ a) (B.chart δ b) ↔
      IsTwistedConjugate H (B.ad δ) a b) ∧
    (∀ a : G, B.centralizer (B.chart δ a) = twistedCentralizer (B.ad δ) a) ∧
    (∀ x : G, x ∈ B.centralizer δ ↔ B.ad δ x = x)

section Measures

local instance (priority := high) quotientMeasurableSpace {G : Type*} [Group G]
    [TopologicalSpace G] (H : Subgroup G) : MeasurableSpace (LeftQuotient H) := borel _

local instance quotientBorelSpace {G : Type*} [Group G] [TopologicalSpace G] (H : Subgroup G) :
    BorelSpace (LeftQuotient H) := ⟨rfl⟩

/-- Comparison at `aδ`, with the centralizer and quotient identified over the
identity of `G`. Both measures are pushed forward by the indicated maps. -/
def OrbitalIntegralStatement : Prop :=
  ∀ {G : Type u} {X : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] [TopologicalSpace X]
    (B : TwistedSpace G X) (h : B.IsTopological) (δ : X) (a : G),
    let c := B.chartHomeomorph h δ
    let θ := B.continuousAd h δ
    let H := B.centralizer (c a)
    let K := twistedCentralizer θ a
    H = K ∧ ∃ (i : H ≃ₜ* K) (j : LeftQuotient H ≃ₜ LeftQuotient K),
      (∀ z : H, (i z : G) = z.val) ∧
      (∀ x : G, j (Quotient.mk _ x) = Quotient.mk _ x) ∧
      (∀ (f : X → ℂ) (q : LeftQuotient H),
        B.orbitFunction (c a) f q = twistedOrbitFunction θ a (f ∘ c) (j q)) ∧
      ∀ (μ : Measure G) (m : Measure H) [m.IsMulRightInvariant]
        (ν : Measure (LeftQuotient H)), IsCompatible H μ m ν →
        letI := isMulRightInvariant_map i m
        IsCompatible K μ (Measure.map i m) (Measure.map j ν) ∧
        ∀ f : X → ℂ,
          (Integrable (B.orbitFunction (c a) f) ν ↔
            Integrable (twistedOrbitFunction θ a (f ∘ c)) (Measure.map j ν)) ∧
          B.orbitalIntegral (c a) ν f = twistedOrbitalIntegral θ a (Measure.map j ν) (f ∘ c)

end Measures
end Langlands.Endoscopy.TwistedSpace
