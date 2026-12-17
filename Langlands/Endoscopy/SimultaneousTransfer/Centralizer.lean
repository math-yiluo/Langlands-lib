import Langlands.Endoscopy.TwistedSpaceStatement
import Langlands.Analysis.Local.QuotientFiniteFiber
import Mathlib.MeasureTheory.Measure.Count

/-! # Character-weighted twisted orbital integrals and the centralizer index -/

noncomputable section
namespace Langlands.Endoscopy.SimultaneousTransfer

open MeasureTheory QuotientIntegration
open scoped ENNReal
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v

variable {G : Type u} [Group G] {X : Type v}

/-- Value `ω(x) f(x⁻¹ p x)` at `Hx` if `ω` kills `H`, and zero otherwise. -/
def weightedOrbit (B : TwistedSpace G X) (p : X) {H : Subgroup G}
    (h : H ≤ B.centralizer p) (ω : G →* ℂˣ) (f : X → ℂ) : LeftQuotient H → ℂ := by
  classical
  exact if hω : H ≤ ω.ker then
    descend H (fun x => (ω x : ℂ) * f (B.conj x p)) (fun z x => by
      have hz : B.conj z.val p = p := h z.property
      have hw : ω z.val = 1 := hω z.property
      rw [B.conj_mul, hz, map_mul, hw, one_mul])
  else 0

/-- Number of components seen on rational points, using left cosets. -/
def componentIndex (H Z : Subgroup G) : ℕ := Nat.card (LeftQuotient (H.subgroupOf Z))

variable [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G]

/-- A subgroup Haar measure and a compatible measure on the left quotient. -/
structure OrbitMeasure (dg : Measure G) (H : Subgroup G) where
  closed : IsClosed (H : Set G)
  dh : Measure H
  [haar : dh.IsHaarMeasure]
  [rightInv : dh.IsMulRightInvariant]
  ν : Measure (LeftQuotient H)
  compat : IsCompatible H dg dh ν

attribute [instance] OrbitMeasure.haar OrbitMeasure.rightInv

/-- Relative normalization by the Weil formula with counting measure on the
finite intermediate quotient. -/
structure Components {dg : Measure G} {H Z : Subgroup G} (le : H ≤ Z)
    (m : OrbitMeasure dg H) (n : OrbitMeasure dg Z) where
  [finite : Finite (LeftQuotient (H.subgroupOf Z))]
  dhz : Measure (H.subgroupOf Z)
  [haar : dhz.IsHaarMeasure]
  [rightInv : dhz.IsMulRightInvariant]
  transport : MeasurePreserving (Subgroup.subgroupOfEquivOfLe le) dhz m.dh
  count : IsCompatible (H.subgroupOf Z) n.dh dhz Measure.count

attribute [instance] Components.haar Components.rightInv

/-- The integral before discriminant normalization. -/
def orbital {dg : Measure G} {H : Subgroup G} (B : TwistedSpace G X) (p : X)
    (h : H ≤ B.centralizer p) (m : OrbitMeasure dg H) (ω : G →* ℂˣ) (f : X → ℂ) : ℂ :=
  ∫ q, weightedOrbit B p h ω f q ∂m.ν

/-- Change `p` to `g⁻¹ p g`, including the factor law at a fixed auxiliary
point with `Δ` extended by zero off its matching locus. -/
def OrbitalCharacterStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {X : Type v} (B : TwistedSpace G X) (p : X) (g : G) (H J : Subgroup G)
    (h : H ≤ B.centralizer p) (j : J ≤ B.centralizer (B.conj g p))
    (dg : Measure G) [dg.IsHaarMeasure] (m : OrbitMeasure dg H) (n : OrbitMeasure dg J)
    (e : H ≃ₜ* J), (∀ a : H, (e a).val = g⁻¹ * a.val * g) →
    MeasurePreserving e m.dh n.dh → ∀ (ω : G →* ℂˣ) (f : X → ℂ),
      orbital B (B.conj g p) j n ω f = (↑((ω g)⁻¹) : ℂ) * orbital B p h m ω f ∧
      ∀ Δ : X → ℂ, (∀ x y, Δ (B.conj x y) = (ω x : ℂ) * Δ y) →
        (Δ p ≠ 0 → B.centralizer p ≤ ω.ker) ∧
        Δ (B.conj g p) * orbital B (B.conj g p) j n ω f = Δ p * orbital B p h m ω f

/-- The quotient projection, vanishing, and cancellation of the inverse index. -/
def CentralizerIndexStatement : Prop :=
  ∀ {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    {X : Type v} [TopologicalSpace X] (B : TwistedSpace G X), B.IsTopological →
    ∀ (p : X) (H : Subgroup G) (h : H ≤ B.centralizer p),
      (∀ z ∈ B.centralizer p, ∀ a ∈ H, Commute z a) →
      ∀ (dg : Measure G) [dg.IsHaarMeasure] (m : OrbitMeasure dg H)
        (n : OrbitMeasure dg (B.centralizer p)), Nonempty (Components h m n) →
        let k := componentIndex H (B.centralizer p)
        m.ν.map (leftQuotientProjection h) = (k : ℝ≥0∞) • n.ν ∧
        ∀ ω : G →* ℂˣ, Continuous (fun x => (ω x : ℂ)) → ∀ f : X → ℂ, Continuous f →
          (¬ B.centralizer p ≤ ω.ker → orbital B p h m ω f = 0) ∧
          (k : ℂ)⁻¹ * orbital B p h m ω f = orbital B p le_rfl n ω f

end Langlands.Endoscopy.SimultaneousTransfer
