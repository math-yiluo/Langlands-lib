import Langlands.Ngo.Counting.FixedMass
import Langlands.Endoscopy.StableOrbit.Orbital

/-! # Summing the local masses over rational classes -/

namespace Langlands.Ngo.Counting

open CategoryTheory MeasureTheory MulAction
open GroupoidCardinality Endoscopy.ActionOrbital QuotientIntegration
open Endoscopy.TwistedConjugacy Endoscopy.StableOrbit

universe u v w t r

/-- Rational cosets and their Haar data for a single twist. The volume `V`
is the volume of the kernel for the measure on the rational stabilizer. -/
def IsOrbitalModel {P : Type u} [Group P] {M : Type v} [MulAction P M]
    (σ : P ≃* P) (τ : M ≃ M) (p : P)
    {F : Type w} [Group F] [TopologicalSpace F] [IsTopologicalGroup F]
    [MeasurableSpace F] [BorelSpace F] {X : Type t} [MulAction F X] (y : X)
    (K : Subgroup F) (U : Set X) (dg : Measure F) (V : ℝ)
    [MeasurableSpace (LeftQuotient (stabilizer F y))]
    (ν : Measure (LeftQuotient (stabilizer F y))) : Prop :=
  let H := stabilizer F y
  IsClosed (H : Set F) ∧ (∃ S, IsUnitTransversal F y K U S) ∧
  ∃ (hb : BorelSpace (LeftQuotient H)) (dt : Measure H) (hr : dt.IsMulRightInvariant),
    letI := hb
    letI := hr
    dt.IsHaarMeasure ∧ IsCompatible H dg dt ν ∧
    ∃ ρ : H →* P, IsOpen (ρ.ker : Set H) ∧ IsCompact (ρ.ker : Set H) ∧
      dt.real (ρ.ker : Set H) = V ∧
      (∀ h : P, h ∈ ρ.range ↔ h * p * (σ h)⁻¹ = p) ∧
      ∃ e : FixedTwist p τ ≃ ↥(TwistedCoset.locus K y U),
        ∀ (a : H) (m n : FixedTwist p τ), ρ a • m.val = n.val ↔
          a.val • (e m).val = (e n).val

/-- Orbital interpretation of the character-weighted cardinality, assuming
the class partition and the coset models with the same kernel volume. -/
def OrbitalMassStatement : Prop :=
  ∀ (P : Type u) [Group P] (M : Type v) [MulAction P M]
    (σ : P ≃* P) (τ : M ≃ M) (he : ∀ h m, τ (h • m) = σ h • τ m)
    (Γ : Type r) [Group Γ] [TopologicalSpace Γ] (G : Type w) [Group G]
    [MulDistribMulAction Γ G] (X : Type t) [MulAction Γ X] [MulAction G X]
    [SMulDistribClass Γ G X] (x : fixedPoints Γ X) [Finite (RationalClasses G x)]
    (h : ∀ g : G, IsLocallyConstant (fun γ : Γ => γ • g)) (A : OrbitalFamily G x)
    (p : RationalClasses G x → P),
    (∀ z : TwistedGroupoid σ τ he, ∃! c, twistClass σ τ he (p c) z) →
    let F := ↥(fixedGroup Γ G)
    ∀ [TopologicalSpace F] [IsTopologicalGroup F] [T2Space F]
      [MeasurableSpace F] [BorelSpace F] (dg : Measure F) [dg.IsHaarMeasure]
      (K : Subgroup F), IsOpen (K : Set F) → IsCompact (K : Set F) → dg (K : Set F) = 1 →
      ∀ (U : Set X) (V : ℝ),
      (∀ c, letI := A.measurableSpace c
            IsOrbitalModel σ τ (p c) ((A.repr c).val • x.val) K U dg V (A.measure c)) →
      ∃ hf : GroupoidCardinality.IsFinite (TwistedGroupoid σ τ he),
        ∀ (χ : P →* ℂˣ) (hχ : ∀ a, χ (σ a) = χ a)
          (weight : LocallyConstantH1 Γ (isotropy G x) → ℂ),
          (∀ c, weight (invariant G x h (A.repr c)) = (χ (p c) : ℂ)) →
          weightedCard hf (twistWeight σ τ he χ hχ) =
            (V : ℂ) * kappaOrbitalIntegral G x h A weight (unitTest U)

end Langlands.Ngo.Counting
