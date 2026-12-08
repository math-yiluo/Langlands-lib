import Langlands.Covering.KazhdanPatterson.KPAdelicSphericalFactorization
import Langlands.Covering.KazhdanPatterson.KPSectionAverageLaw

/-!
# Spherical factorization of averaged Eisenstein sections

For a genuine Eisenstein section, right level invariance passes to its
average. Together with the left inducing laws and the commutator separation
condition at the tame places, this gives the adelic spherical factorization.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic NumberField
open KTheory
open NormalizedTwoCocycle.Extension (inl projection)
open Classical

attribute [local instance] trivialCoefficientAction

universe u w

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (ε : A →* ℂˣ)
  (H : ∀ v, Subgroup (D.localCocycle v).Extension)
  (hT : kpAdelicLocalProduct D H ≤ kpAdelicTorusPreimage D)
  (ω' : kpAdelicLocalProduct D H →* ℂˣ)

local notation "V" => NumberFieldPlace K
local notation:max "E" v:max => NormalizedTwoCocycle.Extension (D.localCocycle v)
local notation "G" => D.cocycle.Extension
local notation "L" => D.liftedLevel
local notation "π" => kpNumberFieldAdelicProjection D
local notation "U" => kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
local notation "S" => kpRationalPowerCenterSubgroup D c σ
local notation "Hs" => kpAdelicLocalProduct D H
local notation "hB" => hT.trans (kpAdelicTorusPreimage_le_borelPreimage D)
local notation "Q" => kpStarQuotient D c σ H

private local instance : TopologicalSpace G := D.adelicTopology
private local instance : MeasurableSpace Q := borel Q

variable {ω : kpPowerCenterPreimage D c →* ℂˣ} {f : D.cocycle.Extension → ℂ}
  {hc : kpPowerCenterPreimage D c ≤ kpAdelicLocalProduct D H}
  (μ : Measure (kpStarQuotient D c σ H))

local notation "Ψ" => kpSectionAverage π Hs S hB ω' μ f

omit [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension] in
/-- The local spherical vector family for the adelic inducing character `ω'`.
At a tame place whose local character is trivial on the inducing subgroup's
intersection with the lifted level, the corresponding vector is normalized by
its value at the identity. -/
def kpLocalSphericalVectorFamily : ∀ v, E v → ℂ :=
  fun v => kpLocalSphericalVector D hA v (H v) (kpLocalSphericalCharacter D H hB ω' v)

include hσ in
/-- The average of a genuine Eisenstein section factors at the tame places where
the section and the inducing character are of integral level and where integral torus lifts
separate the torus elements outside the inducing subgroup by commutators. -/
theorem exists_kpSectionAverageFactorization
    (hH : IsKPLocalMaximalAbelianFamily D H) (hω : IsKPEisensteinCharacter D c σ ε ω)
    (hω' : IsKPStarCharacter D c σ Hs hc ω ω') (hε : Function.Injective ε)
    [SMulInvariantMeasure Hs Q μ]
    (hf : f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω)
    (T : Finset V) (htame : ∀ v ∉ T, v ∈ kpNumberFieldTamePlaces n)
    (hlev : ∀ v ∉ T, L v ⊓ kpLocalTorusPreimage D v ≤ H v)
    (htriv : ∀ v ∉ T, ∀ m ∈ L v ⊓ H v, ∀ h : Hs,
      (h : G) = D.localEmbedding v m → ω' h = 1)
    (hsep : ∀ v ∉ T, ∀ m ∈ kpLocalTorusPreimage D v, m ∉ H v →
      ∃ k ∈ L v ⊓ kpLocalTorusPreimage D v, ¬ Commute k m)
    (hright : ∀ v ∉ T, ∀ k ∈ L v, ∀ e, f (e * D.localEmbedding v k) = f e) :
    ∃ (φ : (∀ v : T, E v.1) → ℂ) (F : ∀ v, E v → ℂ),
      (∀ v ∉ T, IsKPNormalizedSphericalVector D hOpen hπ hA σ hσ H hB ω' v (F v)) ∧
      ∀ x : D.RestrictedLocalCovers,
        Ψ (D.coverMap x) = φ (fun v => x v.1) * ∏ᶠ v : {v // v ∉ T}, F v (x v) := by
  have hlaw := isBorelInducedLaw_kpSectionAverage D c hOpen hπ hA σ hσ H hT ω' μ hH hω' hf
  have hgen (a : A) (e : G) : Ψ (inl D.cocycle a * e) = (ε a : ℂ) * Ψ e := by
    have ha := inl_mem_kpPowerCenterPreimage D c a
    have hωa : ω' ⟨inl D.cocycle a, hc ha⟩ = ε a :=
      (hω'.2.1 ⟨_, ha⟩).trans (hω.2.1 a)
    have hδ : borelHalfModulus π ⟨inl D.cocycle a, hB (hc ha)⟩ = 1 := by
      refine borelHalfModulus_eq_one_of_map_eq_rational _ 1 ?_
      simp only [kpNumberFieldAdelicProjection_inl, map_one]
    simpa only [hωa, hδ, Units.val_one, mul_one] using hlaw.1 ⟨_, hc ha⟩ e
  have hright' (x : G) (hx : ∀ e, f (e * x) = f e) (g : G) : Ψ (g * x) = Ψ g :=
    kpSectionAverage_mul_right_of_invariant D c σ H hT ω' μ x hx g
  obtain ⟨B, hB'⟩ := D.exists_finset_forall_mem_liftedLevelAway_mul_eq_of_hasFiniteLevel hf.1.2.2.1
  obtain ⟨φ, hφ⟩ := exists_kpAdelicSphericalFactorization D hA U H hB ω' ε hlaw hε hgen T
    (fun v hv => ⟨htame v hv, hlev v hv⟩) hH.1
    (fun v hv => kpLocalSphericalCharacter_eq_one D H hB ω' hT v (htame v hv) (htriv v hv))
    hsep (fun v hv k hk => hright' _ (hright v hv k hk))
    ⟨B, fun k hk => hright' k (hB' k hk)⟩
  exact ⟨φ, kpLocalSphericalVectorFamily D hA H hT ω',
    fun v hv => isKPNormalizedSphericalVector_kpLocalSphericalVector D hA H hB ω'
      hOpen hπ σ hσ hT v (htame v hv) (hH.1 v) (htriv v hv), hφ⟩

end Langlands.KazhdanPatterson
