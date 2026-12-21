import Langlands.Endoscopy.CoTempered.MaximalReflection

/-! # Adjointness on the chamber of absolute convergence -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.ReflectionAdjoint
open MeasureTheory Aubert.General GenericIntertwining MaximalReflection
open scoped ComplexConjugate

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {D : Parabolic G} {V : Type v} [AddCommGroup V] [Module ℂ V]

/-- Pair two possibly different twists by restricting both sections to `K`. -/
def cross [MeasurableSpace G] (K : Subgroup G) (ν : Measure G)
    (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ) {σ τ : Representation ℂ D.M V}
    (f : D.sections σ) (g : D.sections τ) : ℂ :=
  ∫ k in (K : Set G), b (D.eval σ f k) (D.eval τ g k) ∂ν

/-- The quotient for the actual inverse representative. -/
abbrev reverseDomain (w : Lift D D) := WeylQuotient D.N D.N w.rep⁻¹

/-- `J'` integrates with the literal inverse lift on the transported inducing space.
The returning representation has the original carrier and action. -/
def ReverseIntegral (w : Lift D D) (τ : Representation ℂ D.M V)
    [MeasurableSpace (reverseDomain w)] (μ' : Measure (reverseDomain w))
    (J' : (D.ind (w.act τ)).IntertwiningMap (D.ind τ)) : Prop :=
  ∀ (g : D.sections (w.act τ)) (x : G), HasWeylIntegral (w.act τ) D.N D.N w.rep⁻¹ μ'
    (D.eval (w.act τ) g) x (D.eval τ (J' g) x)

/-- Geometric and Haar hypotheses for a maximal reflection. The two quotient
measures come from a single radical Haar measure in the same coordinates. -/
structure Geometry (K : Subgroup G) (w : Lift D D)
    [MeasurableSpace D.M] [MeasurableSpace D.N]
    [MeasurableSpace w.domain] [MeasurableSpace (reverseDomain w)]
    (dm : Measure D.M) (dn : Measure D.N) (μ : Measure w.domain)
    (μ' : Measure (reverseDomain w)) : Prop where
  compact : IsCompact (K : Set G)
  isOpen : IsOpen (K : Set G)
  iwasawa : ∀ x : G, ∃ (p : D.P) (k : K), x = p.val * k.val
  closed : IsClosed (D.P : Set G)
  projection : Continuous D.split.projection
  unimodular : IsUnimodularModulus D.N D.closed
  reciprocal : ∀ m : D.M,
    conj (D.half.toMonoidHom (Subgroup.inclusion D.split.levi_le m) : ℂ) *
      (D.half.toMonoidHom (Subgroup.inclusion D.split.levi_le (w.levi m)) : ℂ) = 1
  leviRight : dm.IsMulRightInvariant
  preserves : MeasurePreserving w.levi dm dm
  forward : MeasurePreserving (fun n : D.N => (Quotient.mk _ n : w.domain)) dn μ
  reverse : MeasurePreserving (fun n : D.N => (Quotient.mk _ n : reverseDomain w)) dn μ'

/-- Unnormalized Weyl adjunction for smooth inducing actions in Hermitian duality.
On an exponential line the second action has parameter `-conj s`. -/
def WeylAdjointStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {V : Type v} [AddCommGroup V] [Module ℂ V]
    (D : Parabolic G) (K : Subgroup G) (ν : Measure G) [ν.IsHaarMeasure]
    (w : Lift D D) [MeasurableSpace D.M] [BorelSpace D.M]
    [MeasurableSpace D.N] [BorelSpace D.N]
    [MeasurableSpace w.domain] [MeasurableSpace (reverseDomain w)]
    (dm : Measure D.M) [dm.IsHaarMeasure] [SFinite dm] (dn : Measure D.N) [dn.IsHaarMeasure]
    (μ : Measure w.domain) (μ' : Measure (reverseDomain w))
    (σ τ : Representation ℂ D.M V) (b : V →ₗ⋆[ℂ] V →ₗ[ℂ] ℂ)
    (J : (D.ind σ).IntertwiningMap (D.ind (w.act σ)))
    (J' : (D.ind (w.act τ)).IntertwiningMap (D.ind τ)),
    Geometry K w dm dn μ μ' → IsSmooth σ → IsSmooth τ → IsInner b →
    (∀ m v v', b (σ m v) (τ m v') = b v v') →
    w.Realizes σ μ J → ReverseIntegral w τ μ' J' →
    ∀ f g, cross K ν b (J f) g = cross K ν b f (J' g)

end Langlands.Endoscopy.CoTempered.ReflectionAdjoint
