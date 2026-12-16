import Langlands.Analysis.Local.QuotientCosetVolume
import Mathlib.GroupTheory.GroupAction.Defs
import Mathlib.GroupTheory.Index
import Mathlib.MeasureTheory.Measure.Haar.Basic

/-! # Orbital integrals of a left action

The orbit map uses `g⁻¹ • x` on the quotient by the stabilizer on the left.
For a unit test, a finite double coset decomposition leads to the stabilizer
indices that enter the mass of a quotient groupoid.
-/

noncomputable section
namespace Langlands.Endoscopy.ActionOrbital

open MeasureTheory QuotientIntegration MulAction

universe u v

variable (G : Type u) [Group G] {X : Type v} [MulAction G X] (x : X)

/-- Pullback of a test function to the left quotient by the stabilizer. -/
def orbitFunction {A : Type*} (f : X → A) : LeftQuotient (stabilizer G x) → A :=
  descend (stabilizer G x) (fun g => f (g⁻¹ • x)) (fun h g => by
    have hh : h.val⁻¹ • x = x := (stabilizer G x).inv_mem h.property
    rw [mul_inv_rev, mul_smul, hh])

/-- The orbital integral with a specified quotient measure. -/
def orbitalIntegral [MeasurableSpace (LeftQuotient (stabilizer G x))]
    (ν : Measure (LeftQuotient (stabilizer G x))) (f : X → ℂ) : ℂ :=
  ∫ q, orbitFunction G x f q ∂ν

/-- Characteristic function of a subset of the space acted upon. -/
def unitTest (U : Set X) : X → ℂ := U.indicator (fun _ => 1)

/-- Representatives of the double cosets where the unit test is nonzero. -/
def IsUnitTransversal (K : Subgroup G) (U : Set X) (S : Finset G) : Prop :=
  (S : Set G).PairwiseDisjoint (cosetImage (stabilizer G x) K) ∧
  ∀ g : G, g⁻¹ • x ∈ U ↔ ∃ s ∈ S, Quotient.mk _ g ∈ cosetImage (stabilizer G x) K s

/-- The subgroup `H ∩ g K g⁻¹` of `H`, for use in relative indices. -/
def cosetStabilizer (H K : Subgroup G) (g : G) : Subgroup H :=
  K.comap ((MulAut.conj g⁻¹).toMonoidHom.comp H.subtype)

/-- The integral of the unit test is the sum of reciprocal stabilizer volumes.
Multiplication by the volume of a common compact open subgroup gives the sum
of the reciprocal relative indices. -/
def UnitMassStatement : Prop :=
  ∀ (G : Type u) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (X : Type v) [MulAction G X] (x : X),
    let H := stabilizer G x
    IsClosed (H : Set G) →
    ∀ [MeasurableSpace H] [BorelSpace H] [MeasurableSpace (LeftQuotient H)]
      [BorelSpace (LeftQuotient H)] (dg : Measure G) [dg.IsHaarMeasure]
      (dt : Measure H) [dt.IsHaarMeasure] [dt.IsMulRightInvariant]
      (ν : Measure (LeftQuotient H)), IsCompatible H dg dt ν →
      ∀ (K : Subgroup G), IsOpen (K : Set G) → IsCompact (K : Set G) → dg (K : Set G) = 1 →
      ∀ (U : Set X) (S : Finset G), IsUnitTransversal G x K U S →
        Integrable (orbitFunction G x (unitTest U)) ν ∧
        orbitalIntegral G x ν (unitTest U) =
          ∑ g ∈ S, (dt.real (conjugateIntersection H K g) : ℂ)⁻¹ ∧
        ∀ L : Subgroup H, IsOpen (L : Set H) → IsCompact (L : Set H) →
          (∀ g ∈ S, L ≤ cosetStabilizer G H K g) →
          (∀ g ∈ S, 0 < L.relIndex (cosetStabilizer G H K g)) ∧
          (dt.real (L : Set H) : ℂ) * orbitalIntegral G x ν (unitTest U) =
            ∑ g ∈ S, (L.relIndex (cosetStabilizer G H K g) : ℂ)⁻¹

end Langlands.Endoscopy.ActionOrbital
