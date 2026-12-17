import Langlands.Endoscopy.Weighted.HyperspecialUnit
import Langlands.Endoscopy.StableOrbit.Orbital

/-! # Discriminant-normalized weighted Lie integrals -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open ActionOrbital StableOrbit MeasureTheory QuotientIntegration MulAction

universe u v w z i j k a b

/-- Sum with one coefficient per ordinary class. `G` is the rational ambient
group even when the ordinary classes in `C` are taken inside a proper Levi. -/
def lieClassSum (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {L : Type v} [LieRing L] [LieAlgebra F L]
    [FiniteDimensional F L] (G : Type w) [Group G] [MulAction G L]
    {I : Type i} [Finite I] {V : Type j} [NormedAddCommGroup V] [NormedSpace ℝ V]
    [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
    {C : Type k} [Finite C] (point : C → L) (f : L → ℂ)
    [m : ∀ c, MeasurableSpace (LeftQuotient (stabilizer G (point c)))]
    (ν : ∀ c, Measure (LeftQuotient (stabilizer G (point c)))) (μ : Measure V)
    [μ.IsAddHaarMeasure] (Y : ∀ c, LeftQuotient (stabilizer G (point c)) → I → V)
    (weight : C → ℂ) : ℂ :=
  letI := Fintype.ofFinite C
  ∑ c, weight c * weightedLieIntegral F G (point c) (ν c) μ (Y c) f

/-- Transporters in the geometric Levi select one point of its stable orbit
per rational class, independently of the measures for the ambient group. -/
structure LieClassPoints {Γ : Type z} (M : Type a) {X : Type b} [Group Γ] [Group M]
    [MulDistribMulAction Γ M] [MulAction Γ X] [MulAction M X] (x : fixedPoints Γ X) where
  repr : RationalClasses M x → Transporter M x
  class_repr : ∀ c, rationalClass M x (repr c) = c

/-- Forget the Levi quotient measures when passing to ambient integrals. -/
def LieClassPoints.ofOrbitalFamily {Γ : Type z} {M : Type a} {X : Type b} [Group Γ] [Group M]
    [MulDistribMulAction Γ M] [MulAction Γ X] [MulAction M X] {x : fixedPoints Γ X}
    (A : OrbitalFamily M x) : LieClassPoints M x :=
  ⟨A.repr, A.class_repr⟩

/-- The points for `lieClassSum` with class set `RationalClasses M x`. -/
def LieClassPoints.point {Γ : Type z} {M : Type a} {X : Type b} [Group Γ] [Group M]
    [MulDistribMulAction Γ M] [MulAction Γ X] [MulAction M X] {x : fixedPoints Γ X}
    (A : LieClassPoints M x) {L : Type v} (embed : fixedPoints Γ X → L)
    (c : RationalClasses M x) : L :=
  embed ⟨(A.repr c).val • x.val, (A.repr c).property⟩

/-- A rational change of representative which transports the quotient measure
and translates the family of vertices preserves the normalized class integral. -/
def LieClassChangeStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {L : Type v} [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]
    (G : Type w) [Group G] [MulAction G L] (x y : L) (r : G), r • x = y →
    (∃ e : L ≃ₗ⁅F⁆ L, e x = y) →
    ∀ (f : L → ℂ) [MeasurableSpace (LeftQuotient (stabilizer G x))]
      [MeasurableSpace (LeftQuotient (stabilizer G y))]
      (ν : Measure (LeftQuotient (stabilizer G x))) (ν' : Measure (LeftQuotient (stabilizer G y)))
      (E : LeftQuotient (stabilizer G x) ≃ᵐ LeftQuotient (stabilizer G y)),
      (∀ g : G, E (Quotient.mk _ g) = Quotient.mk _ (r * g)) → MeasurePreserving E ν ν' →
      ∀ {I : Type i} [Finite I] {V : Type j} [NormedAddCommGroup V] [NormedSpace ℝ V]
        [FiniteDimensional ℝ V] [MeasurableSpace V] [BorelSpace V]
        (μ : Measure V) [μ.IsAddHaarMeasure]
        (Y : LeftQuotient (stabilizer G x) → I → V)
        (Y' : LeftQuotient (stabilizer G y) → I → V),
        (∀ q, ∃ t, ∀ p, Y' (E q) p = t + Y q p) →
        weightedLieIntegral F G x ν μ Y f = weightedLieIntegral F G y ν' μ Y' f

end Langlands.Endoscopy.Weighted
