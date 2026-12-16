import Langlands.Endoscopy.ActionOrbital
import Langlands.Group.TwistedCoset
import Langlands.Ngo.Counting.TwistedPoint
import Mathlib.CategoryTheory.ObjectProperty.FullSubcategory

/-! # The orbital mass of a Frobenius conjugacy class -/

namespace Langlands.Ngo.Counting

open CategoryTheory MeasureTheory MulAction
open GroupoidCardinality Endoscopy.ActionOrbital QuotientIntegration

universe u v w t

/-- Objects with twist Frobenius-conjugate to `p`. The full subcategory
retains all changes of trivialization between these objects. -/
def twistClass {P : Type u} [Group P] {M : Type v} [MulAction P M]
    (σ : P ≃* P) (τ : M ≃ M) (he : ∀ h m, τ (h • m) = σ h • τ m) (p : P) :
    ObjectProperty (TwistedGroupoid σ τ he) :=
  fun z => ∃ h : P, h * z.back.twist * (σ h)⁻¹ = p

/-- Local mass for one class, given rational coset descent on points
and the homomorphism on stabilizers, with compact open kernel. -/
def FixedMassStatement : Prop :=
  ∀ (P : Type u) [Group P] (M : Type v) [MulAction P M]
    (σ : P ≃* P) (τ : M ≃ M) (he : ∀ h m, τ (h • m) = σ h • τ m) (p : P)
    (G : Type w) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [MeasurableSpace G] [BorelSpace G] (X : Type t) [MulAction G X] (x : X),
    let H := stabilizer G x
    IsClosed (H : Set G) →
    ∀ [MeasurableSpace H] [BorelSpace H] [MeasurableSpace (LeftQuotient H)]
      [BorelSpace (LeftQuotient H)] (dg : Measure G) [dg.IsHaarMeasure]
      (dt : Measure H) [dt.IsHaarMeasure] [dt.IsMulRightInvariant]
      (ν : Measure (LeftQuotient H)), IsCompatible H dg dt ν →
      ∀ (K : Subgroup G), IsOpen (K : Set G) → IsCompact (K : Set G) → dg (K : Set G) = 1 →
      ∀ (U : Set X) (S : Finset G), IsUnitTransversal G x K U S →
      ∀ (ρ : H →* P), IsOpen (ρ.ker : Set H) → IsCompact (ρ.ker : Set H) →
      (∀ h : P, h ∈ ρ.range ↔ h * p * (σ h)⁻¹ = p) →
      ∀ (e : FixedTwist p τ ≃ ↥(TwistedCoset.locus K x U)),
      (∀ (a : H) (m n : FixedTwist p τ), ρ a • m.val = n.val ↔
        a.val • (e m).val = (e n).val) →
      ∃ hf : GroupoidCardinality.IsFinite (twistClass σ τ he p).FullSubcategory,
        ∀ (χ : P →* ℂˣ) (hχ : ∀ h, χ (σ h) = χ h),
          weightedCard hf ((twistWeight σ τ he χ hχ).pullback (twistClass σ τ he p).ι) =
            (χ p : ℂ) * ((dt.real (ρ.ker : Set H) : ℂ) * orbitalIntegral G x ν (unitTest U))

end Langlands.Ngo.Counting
