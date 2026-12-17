import Langlands.Endoscopy.SimultaneousTransfer
import Langlands.Endoscopy.SimultaneousTransfer.Centralizer
import Langlands.HarmonicAnalysis.Basic

noncomputable section
namespace Langlands.Endoscopy.SimultaneousTransfer

open MeasureTheory QuotientIntegration HarmonicAnalysis
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v w

/-- The orbit map on a quotient by a subgroup of the stabilizer. -/
def cosetOrbit {A : Type u} [Group A] {X : Type v} (B : TwistedSpace A X)
    (p : X) {H : Subgroup A} (h : H ≤ B.centralizer p) : LeftQuotient H → X :=
  descend H (fun x => B.conj x p) (fun z x => by
    have hz : B.conj z.val p = p := h z.property
    rw [B.conj_mul, hz])

/-- A continuous function supported over a compact set via a proper map is integrable
for a compatible quotient measure. This also applies to central-character sections. -/
def OrbitIntegrableStatement : Prop :=
  ∀ {A : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [MeasurableSpace A] [BorelSpace A] [T2Space A] [LocallyCompactSpace A]
    [SecondCountableTopology A] {X : Type v} [TopologicalSpace X] [T2Space X]
    (H : Subgroup A) (dg : Measure A) (m : OrbitMeasure dg H)
    (π : LeftQuotient H → X), IsProperMap π →
    ∀ f : LeftQuotient H → ℂ, Continuous (fun x : A => f (Quotient.mk _ x)) →
      (∃ K : Set X, IsCompact K ∧ ∀ q, f q ≠ 0 → π q ∈ K) → Integrable f m.ν

/-- Integrability for any proper orbit map, including the zero convention. -/
def WeightedIntegrableStatement : Prop :=
  ∀ {A : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [MeasurableSpace A] [BorelSpace A] [T2Space A] [LocallyCompactSpace A]
    [SecondCountableTopology A] {X : Type v} [TopologicalSpace X] [T2Space X]
    (B : TwistedSpace A X) (p : X) (H : Subgroup A) (h : H ≤ B.centralizer p),
    IsProperMap (cosetOrbit B p h) → ∀ (dg : Measure A) (m : OrbitMeasure dg H)
      (ω : A →* ℂˣ), Continuous (fun x => (ω x : ℂ)) → ∀ f : SchwartzBruhat X,
      Integrable (weightedOrbit B p h ω f) m.ν

/-- The weighted restriction to the orbit, before integration. -/
def weightedRestriction {A : Type u} [Group A] {X : Type v} [TopologicalSpace X]
    (B : TwistedSpace A X) (p : X) {H : Subgroup A} (h : H ≤ B.centralizer p)
    (ω : A →* ℂˣ) : SchwartzBruhat X →ₗ[ℂ] (LeftQuotient H → ℂ) where
  toFun f := weightedOrbit B p h ω f
  map_add' f g := by
    unfold weightedOrbit
    split
    · funext q
      induction q using Quotient.inductionOn with
      | _ a => exact mul_add (ω a : ℂ) (f (B.conj a p)) (g (B.conj a p))
    · exact (zero_add _).symm
  map_smul' c f := by
    unfold weightedOrbit
    split
    · funext q
      induction q using Quotient.inductionOn with
      | _ a => exact mul_left_comm (ω a : ℂ) c (f (B.conj a p))
    · exact (smul_zero _).symm

/-- Integration of a linear family of absolutely integrable orbit restrictions. -/
def integrateForms {V : Type w} [AddCommGroup V] [Module ℂ V]
    {Y : Type u} [MeasurableSpace Y] (ν : Measure Y) (R : V →ₗ[ℂ] (Y → ℂ))
    (h : ∀ f : V, Integrable (R f) ν) : V →ₗ[ℂ] ℂ where
  toFun f := ∫ q, R f q ∂ν
  map_add' f g := by
    rw [map_add]
    exact integral_add (h f) (h g)
  map_smul' c f := by
    rw [map_smul]
    exact integral_smul c (R f)

/-- Coordinates in the complex line on the chosen Haar measure. -/
def measureFrame : HaarFrame.{u} where
  Line := ULift.{u} ℂ
  coord := ULift.moduleEquiv

end Langlands.Endoscopy.SimultaneousTransfer
