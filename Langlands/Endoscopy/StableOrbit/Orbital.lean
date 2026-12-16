import Langlands.Endoscopy.ActionOrbital
import Langlands.Endoscopy.StableOrbit

/-! # Stable and weighted orbital sums on one geometric orbit

For each rational class, choose a transporter from the fixed base point and a
measure on the left quotient of the rational group by the rational stabilizer.
The weight is evaluated on the locally constant cohomology class of that
transporter, in the stabilizer of the base point.
-/

noncomputable section
namespace Langlands.Endoscopy.StableOrbit

open TwistedConjugacy ActionOrbital MeasureTheory QuotientIntegration

universe u v w

variable {Γ : Type u} (G : Type v) {X : Type w} [Group Γ] [Group G]
  [MulDistribMulAction Γ G] [MulAction Γ X] [MulAction G X]
  (x : MulAction.fixedPoints Γ X)

/-- Left cosets for the orbital integral at the endpoint of `g`. -/
abbrev OrbitQuotient (g : Transporter G x) :=
  LeftQuotient (MulAction.stabilizer (fixedGroup Γ G) (g.val • x.val))

/-- Choices of representatives and quotient measures for a stable orbit. -/
structure OrbitalFamily where
  repr : RationalClasses G x → Transporter G x
  class_repr : ∀ c, rationalClass G x (repr c) = c
  measurableSpace : ∀ c, MeasurableSpace (OrbitQuotient G x (repr c))
  measure : ∀ c, @Measure (OrbitQuotient G x (repr c)) (measurableSpace c)

/-- An individual summand before weighting. -/
def classIntegral (A : OrbitalFamily G x) (f : X → ℂ) (c : RationalClasses G x) : ℂ :=
  letI := A.measurableSpace c
  orbitalIntegral (fixedGroup Γ G) ((A.repr c).val • x.val) (A.measure c) f

/-- Rational changes of representative `y ↦ r • y` with quotient measures
transported by `[a] ↦ [r * a]`. -/
def IsTransported (A B : OrbitalFamily G x) : Prop :=
  ∀ c : RationalClasses G x,
    letI := A.measurableSpace c
    letI := B.measurableSpace c
    ∃ r : fixedGroup Γ G, r • ((A.repr c).val • x.val) = (B.repr c).val • x.val ∧
      ∃ e : OrbitQuotient G x (A.repr c) ≃ᵐ OrbitQuotient G x (B.repr c),
        (∀ a : fixedGroup Γ G, e (Quotient.mk _ a) = Quotient.mk _ (r * a)) ∧
        MeasurePreserving e (A.measure c) (B.measure c)

/-- The unweighted sum, with one term for each rational class. -/
def stableOrbitalIntegral [Finite (RationalClasses G x)] (A : OrbitalFamily G x)
    (f : X → ℂ) : ℂ :=
  letI := Fintype.ofFinite (RationalClasses G x)
  ∑ c, classIntegral G x A f c

variable [TopologicalSpace Γ] [SMulDistribClass Γ G X]

/-- The class of `g⁻¹ * (σ • g)` with its local constancy witness. -/
def invariant (h : ∀ g : G, IsLocallyConstant (fun σ : Γ => σ • g))
    (g : Transporter G x) : LocallyConstantH1 Γ (isotropy G x) := by
  refine ⟨Quotient.mk _ (transporterCocycle G x g), transporterCocycle G x g, ?_, rfl⟩
  exact IsLocallyConstant.desc _ Subtype.val
    ((h g.val).comp (fun a => g.val⁻¹ * a)) Subtype.val_injective

/-- The κ-orbital sum, given the function of a class obtained by pairing with κ. -/
def kappaOrbitalIntegral [Finite (RationalClasses G x)]
    (h : ∀ g : G, IsLocallyConstant (fun σ : Γ => σ • g))
    (A : OrbitalFamily G x) (weight : LocallyConstantH1 Γ (isotropy G x) → ℂ)
    (f : X → ℂ) : ℂ :=
  letI := Fintype.ofFinite (RationalClasses G x)
  ∑ c, weight (invariant G x h (A.repr c)) * classIntegral G x A f c

/-- Independence under rational translation with transported quotient measures,
and the specialization to the trivial weight. -/
def OrbitalIndependenceStatement : Prop :=
  ∀ (Γ : Type u) (G : Type v) (X : Type w) [Group Γ] [Group G]
    [MulDistribMulAction Γ G] [MulAction Γ X] [MulAction G X]
    [TopologicalSpace Γ] [SMulDistribClass Γ G X] (x : MulAction.fixedPoints Γ X)
    [Finite (RationalClasses G x)]
    (h : ∀ g : G, IsLocallyConstant (fun σ : Γ => σ • g))
    (A B : OrbitalFamily G x), IsTransported G x A B →
    ∀ (weight : LocallyConstantH1 Γ (isotropy G x) → ℂ) (f : X → ℂ),
      kappaOrbitalIntegral G x h A weight f = kappaOrbitalIntegral G x h B weight f ∧
      stableOrbitalIntegral G x A f = stableOrbitalIntegral G x B f ∧
      kappaOrbitalIntegral G x h A (fun _ => 1) f = stableOrbitalIntegral G x A f

end Langlands.Endoscopy.StableOrbit
