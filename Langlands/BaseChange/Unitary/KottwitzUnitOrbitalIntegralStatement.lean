import Langlands.BaseChange.Unitary.KottwitzLevelTopology
import Langlands.Analysis.Local.QuotientMeasureEquiv
import Langlands.TraceFormula.CompactOpenOrbitalIntegral

/-! The measured part of Kottwitz's fixed-coset correspondence. -/

noncomputable section

namespace Langlands.BaseChange.Unitary

open Langlands.QuotientIntegration Langlands.TraceFormula
open MeasureTheory MeasureTheory.Measure
open scoped ENNReal

universe u

namespace KottwitzBorel

scoped instance subgroupMeasurableSpace {H : Type*} [Group H] [TopologicalSpace H]
    (J : Subgroup H) : MeasurableSpace J := borel J

scoped instance subgroupBorelSpace {H : Type*} [Group H] [TopologicalSpace H]
    (J : Subgroup H) : BorelSpace J := ⟨rfl⟩

scoped instance quotientMeasurableSpace {H : Type*} [Group H] [TopologicalSpace H]
    (J : Subgroup H) : MeasurableSpace (LeftQuotient J) := borel _

scoped instance quotientBorelSpace {H : Type*} [Group H] [TopologicalSpace H]
    (J : Subgroup H) : BorelSpace (LeftQuotient J) := ⟨rfl⟩

end KottwitzBorel

section Formula

variable {H : Type u} [Group H] [TopologicalSpace H]
variable (θ : H →* H) (δ : H) (K : OpenSubgroup H)
variable [MeasurableSpace (twistedCentralizer θ δ)]
variable [MeasurableSpace (LeftQuotient (twistedCentralizer θ δ))]

/-- The total mass of the contributing orbits, with each orbit indexed by its
actual double coset and weighted by the inverse volume of its stabilizer. -/
def unitStabilizerSum (m : Measure (twistedCentralizer θ δ)) : ℝ≥0∞ :=
  ∑' d : compactOpenTwistedDoubleCosets θ δ K,
    (m {h : twistedCentralizer θ δ | d.val.out⁻¹ * (h : H) * d.val.out ∈ K})⁻¹

/-- The orbit sum and its integrability criterion for a level of volume one. -/
def unitOrbitFormula (m : Measure (twistedCentralizer θ δ))
    (ν : Measure (LeftQuotient (twistedCentralizer θ δ))) : Prop :=
  let f := (K : Set H).indicator (fun _ => (1 : ℂ))
  let S := unitStabilizerSum θ δ K m
  twistedOrbitalIntegral θ δ ν f = (S.toReal : ℂ) ∧
    (Integrable (twistedOrbitFunction θ δ f) ν ↔ S ≠ ∞) ∧
    (Finite (compactOpenTwistedDoubleCosets θ δ K) → Integrable (twistedOrbitFunction θ δ f) ν)

omit [MeasurableSpace (twistedCentralizer θ δ)] in
/-- Absence of a fixed coset forces the orbit function and orbital integral to vanish. -/
def unitVanishing : Prop :=
  ¬ Nonempty (twistedFixedCosets θ δ K.toSubgroup) →
    (twistedOrbitFunction θ δ ((K : Set H).indicator (fun _ => (1 : ℂ))) = 0) ∧
    ∀ ν : Measure (LeftQuotient (twistedCentralizer θ δ)),
      twistedOrbitalIntegral θ δ ν ((K : Set H).indicator (fun _ => (1 : ℂ))) = 0

end Formula

open scoped KottwitzBorel

namespace KottwitzLevel

variable {A : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
variable (D : KottwitzLevel A) (t : KottwitzTwist D.l)

/-- Comparison with normalized ambient Haar measures and with the centralizer
measure pushed forward by the specified homeomorphism. -/
def unitMatching (γ : D.G) (δ : D.GE) (ko : IsOpen (D.KE : Set D.GE))
    (e : D.ordinaryCentralizer γ ≃ₜ* D.centralizer t δ) : Prop :=
  ∀ (μG : Measure D.G) (μE : Measure D.GE)
    [IsHaarMeasure μG] [IsHaarMeasure μE]
    (m : Measure (D.ordinaryCentralizer γ)) [IsHaarMeasure m] [IsMulRightInvariant m],
    let mE := Measure.map e m
    letI : IsMulRightInvariant mE := isMulRightInvariant_map e m
    ∀ (νG : Measure (LeftQuotient (D.ordinaryCentralizer γ)))
      (νE : Measure (LeftQuotient (D.centralizer t δ))),
      IsCompatible _ μG m νG → IsCompatible _ μE mE νE →
      μG (D.K : Set D.G) = 1 → μE (D.KE : Set D.GE) = 1 →
      let θG := MonoidHom.id D.G
      let θE := (D.theta t).toMonoidHom
      let fG := (D.K : Set D.G).indicator (fun _ => (1 : ℂ))
      let fE := (D.KE : Set D.GE).indicator (fun _ => (1 : ℂ))
      unitOrbitFormula θG γ (D.openK ko) m νG ∧ unitOrbitFormula θE δ (D.openKE ko) mE νE ∧
      twistedOrbitalIntegral θG γ νG fG = twistedOrbitalIntegral θE δ νE fE ∧
      (Integrable (twistedOrbitFunction θG γ fG) νG ↔
        Integrable (twistedOrbitFunction θE δ fE) νE)

/-- The topological conclusions, vanishing on either side, and equality for
corresponding pairs with compatible quotient measures. -/
def unitOrbitalConclusions (ko : IsOpen (D.KE : Set D.GE)) : Prop :=
  IsClosed (Set.range D.includeFixed) ∧ IsOpen (D.K : Set D.G) ∧ IsCompact (D.K : Set D.G) ∧
    (∀ γ, unitVanishing (MonoidHom.id D.G) γ (D.openK ko)) ∧
    (∀ δ, unitVanishing (D.theta t).toMonoidHom δ (D.openKE ko)) ∧
    ∀ γ δ c, D.correspondsThrough t γ δ c →
      ∃ e : D.ordinaryCentralizer γ ≃ₜ* D.centralizer t δ,
        (∀ h, ((e h : D.GE) : A) = c * ((h : D.G) : A) * c⁻¹) ∧ D.unitMatching t γ δ ko e

end KottwitzLevel

/-- Kottwitz's comparison of unit orbital integrals in the topological setting. -/
def KottwitzUnitOrbitalIntegralStatement : Prop :=
  ∀ {A : Type u} [Group A] (D : KottwitzLevel A) (t : KottwitzTwist D.l)
    [TopologicalSpace A] [IsTopologicalGroup A] [T2Space A]
    [LocallyCompactSpace D.GE] [SecondCountableTopology D.GE],
    Continuous D.σ → IsCompact (D.KE : Set D.GE) →
    ∀ ko : IsOpen (D.KE : Set D.GE), D.unitOrbitalConclusions t ko

end Langlands.BaseChange.Unitary
