import Langlands.Ngo.Counting.OrbitalMass
import Langlands.CategoryTheory.GroupoidPartitionProof
import Langlands.Ngo.Counting.FixedMassProof

/-! # The character-weighted mass as a κ-orbital integral -/

namespace Langlands.Ngo.Counting

open CategoryTheory MeasureTheory MulAction
open GroupoidCardinality Endoscopy.ActionOrbital QuotientIntegration
open Endoscopy.TwistedConjugacy Endoscopy.StableOrbit

universe u v w t r

private theorem twistClass_iso {P : Type u} [Group P] {M : Type v} [MulAction P M]
    {σ : P ≃* P} {τ : M ≃ M} {he : ∀ h m, τ (h • m) = σ h • τ m}
    (p : P) {x y : TwistedGroupoid σ τ he} (i : x ≅ y) :
    twistClass σ τ he p x → twistClass σ τ he p y := by
  rintro ⟨h, hh⟩
  let a : P := i.inv.hom
  have ha : a • y.back = x.back := i.inv.map_val
  have ht : a * y.back.twist * (σ a)⁻¹ = x.back.twist := congrArg TwistedPoint.twist ha
  refine ⟨h * a, ?_⟩
  rw [← hh, ← ht, map_mul, mul_inv_rev]
  simp only [mul_assoc]

/-- Evaluate a single class using the common kernel volume of the orbital models. -/
private theorem model_mass
    {P : Type u} [Group P] {M : Type v} [MulAction P M] {σ : P ≃* P} {τ : M ≃ M}
    (he : ∀ h m, τ (h • m) = σ h • τ m) {p : P}
    {F : Type w} [Group F] [TopologicalSpace F] [IsTopologicalGroup F] [T2Space F]
    [MeasurableSpace F] [BorelSpace F] {X : Type t} [MulAction F X] {y : X}
    {K : Subgroup F} {U : Set X} {dg : Measure F} [dg.IsHaarMeasure] {V : ℝ}
    [MeasurableSpace (LeftQuotient (stabilizer F y))]
    {ν : Measure (LeftQuotient (stabilizer F y))}
    (hKo : IsOpen (K : Set F)) (hKc : IsCompact (K : Set F)) (hK : dg (K : Set F) = 1)
    (hm : IsOrbitalModel σ τ p y K U dg V ν) :
    ∃ hf : GroupoidCardinality.IsFinite (twistClass σ τ he p).FullSubcategory,
      ∀ (χ : P →* ℂˣ) (hχ : ∀ a, χ (σ a) = χ a),
        weightedCard hf ((twistWeight σ τ he χ hχ).pullback (twistClass σ τ he p).ι) =
          (χ p : ℂ) * ((V : ℂ) * orbitalIntegral F y ν (unitTest U)) := by
  obtain ⟨hH, ⟨S, hS⟩, hb, dt, hr, ht, hν, ρ, hLo, hLc, rfl, hp, e, heq⟩ := hm
  exact fixedMass P M σ τ he p F X y hH dg dt ν hν K hKo hKc hK U S hS ρ hLo hLc hp e heq

/-- Summing the masses of the rational classes gives the κ-orbital integral
multiplied by the common kernel volume. -/
theorem orbitalMass : OrbitalMassStatement.{u,v,w,t,r} := by
  classical
  intro P _ M _ σ τ he Γ _ _ G _ _ X _ _ _ x _ h A p hu F _ _ _ _ _ dg _ K hKo hKc hK U V hm
  let _ := Fintype.ofFinite (RationalClasses G x)
  have hc (c : RationalClasses G x) :
      ∃ hf : GroupoidCardinality.IsFinite (twistClass σ τ he (p c)).FullSubcategory,
        ∀ (χ : P →* ℂˣ) (hχ : ∀ a, χ (σ a) = χ a),
          weightedCard hf ((twistWeight σ τ he χ hχ).pullback (twistClass σ τ he (p c)).ι) =
            (χ (p c) : ℂ) * ((V : ℂ) * classIntegral G x A (unitTest U) c) := by
    let _ := A.measurableSpace c
    exact model_mass he hKo hKc hK (hm c)
  choose hf hh using hc
  obtain ⟨H, hsum⟩ := GroupoidCardinality.partition (TwistedGroupoid σ τ he) _
    (fun c => twistClass σ τ he (p c)) hu (fun c => twistClass_iso (p c)) hf
  refine ⟨H, fun χ hχ weight hw => ?_⟩
  rw [hsum, kappaOrbitalIntegral, Finset.mul_sum]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [hh c χ hχ, hw, mul_left_comm]

end Langlands.Ngo.Counting
