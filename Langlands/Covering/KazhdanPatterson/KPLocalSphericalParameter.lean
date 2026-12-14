import Langlands.Covering.KazhdanPatterson.KPLocalHeckeOperator
import Langlands.Covering.KazhdanPatterson.KPSphericalTestParameter

/-! # The parameter determined by fixed vectors on the automorphic quotient -/

noncomputable section

set_option autoImplicit false
set_option Elab.async false
set_option maxHeartbeats 1800000

namespace Langlands.KazhdanPatterson

open MeasureTheory MeasureTheory.Measure Correspondence Langlands.Unramified Langlands.Global

attribute [local instance] trivialCoefficientAction

variable {K : Type} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type*}
  [CommGroup A]
  {D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A}
  {σ : RationalGL K r →* D.cocycle.Extension}
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]

variable {ν : Measure (KPAutomorphicQuotient D σ)} (hν : IsKPQuotientRightInvariant D σ ν)

local notation "H" => Lp ℂ 2 ν
local notation "π" => kpL2RightAction ν hν

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
  (μ : Measure G) [μ.IsHaarMeasure] (j : G →* D.cocycle.Extension)
  (hc : ∀ x, Continuous fun g => kpL2RightAction ν hν (j g) x)
  (U : OpenSubgroup G) (hU : IsCompact (U : Set G))
  {p : ℕ} [Fact p.Prime] (E : PadicField.{0} p) {m : ℕ}
  (f : Fin (m + 2) → Hecke.HeckeAlgebra.Corner μ U hU)
  (X : Submodule ℂ (Lp ℂ 2 ν))

local notation "Y" => kpLocalHeckeOperator hν μ j hc

open Classical in
/-- The good-place parameter from the actual scalar actions on fixed vectors
of an automorphic subspace. Use the all-ones tuple if no parameter exists. -/
def kpLocalSphericalParameter : Eigenvalues (m + 1) :=
  let P := fun s : Eigenvalues (m + 1) => ∀ i, ∀ x ∈ X, (∀ g ∈ U, π (j g) x = x) →
    Y (Character.cornerTestFunction μ U hU (f i)) x = standardHeckeScalar E s i • x
  if h : ∃ s, P s then h.choose else Eigenvalues.ofTuple (fun _ => 1)

local notation "u" => kpLocalSphericalParameter hν μ j hc U hU E f X

variable [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  {V : Type*} [AddCommGroup V] [Module ℂ V] (τ : Representation ℂ G V)
  (ha : IsAdmissible τ) (hd : Module.finrank ℂ (fixedVectors τ U.toSubgroup) = 1)
  (h0 : f 0 = 1) (hl : IsUnit (f (Fin.last (m + 1))))
  (hi : IsKPL2RightTranslationIsotypic ν hν τ j X)
  (hx : ∃ x ∈ X, x ≠ 0 ∧ ∀ g ∈ U, kpL2RightAction ν hν (j g) x = x)

local notation "χ" => kpSphericalCornerCharacter μ τ ha U hU hd

include h0 hl hi hx in
/-- Each smooth isotypic realization gives the same parameter once the
ambient subspace has a nonzero fixed vector. -/
theorem kpLocalSphericalParameter_eq :
    u = kpSphericalTestParameter μ τ ha U hU hd E f (by rw [h0, map_one]) ((hl.map χ).ne_zero) := by
  classical
  let s := kpSphericalTestParameter μ τ ha U hU hd E f (by rw [h0, map_one]) ((hl.map χ).ne_zero)
  have hs (i : Fin (m + 2)) : standardHeckeScalar E s i = χ (f i) :=
    kpSphericalTestParameter_spec μ τ ha U hU hd E f _ _ i
  have hy (i) (x) (hX : x ∈ X) (hfix : ∀ g ∈ U, π (j g) x = x) :
      Y (Character.cornerTestFunction μ U hU (f i)) x = standardHeckeScalar E s i • x := by
    rw [hs]
    exact IsKPL2RightTranslationIsotypic.heckeOperator_scalar hν μ j hc U hU hi ha.1 (f i)
      (χ (f i)) (cornerAction_eq_distribution_smul μ τ ha U hU hd (f i)) hX hfix
  unfold kpLocalSphericalParameter
  dsimp only
  split
  · rename_i h
    obtain ⟨x, hX, hn, hfix⟩ := hx
    apply eq_of_standardHeckeScalar_eq E
    intro i
    exact smul_left_injective ℂ hn ((h.choose_spec i x hX hfix).symm.trans (hy i x hX hfix))
  · rename_i h
    exact (h ⟨s, hy⟩).elim

include h0 hl hi hx hd in
theorem kpLocalSphericalParameter_letters [IsInvInvariant μ] (hu : IsUnitarizable τ)
    (i : Fin (m + 2)) :
    ‖standardHeckeScalar E u i‖ ≤ (∫ g, ‖f i g‖ ∂μ) ∧
    ∀ (b : Bool) (x : fixedVectors τ U.toSubgroup),
      Hecke.cornerAction μ τ ha.1 U hU (if b then star (f i) else f i) x =
        (if b then starRingEnd ℂ (standardHeckeScalar E u i) else standardHeckeScalar E u i) • x := by
  rw [kpLocalSphericalParameter_eq hν μ j hc U hU E f X τ ha hd h0 hl hi hx]
  exact kpSphericalTestParameter_letters μ τ ha U hU hd E f _ _ hu i

omit [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] in
include hi hx μ hc hU in
/-- The nonzero ambient fixed vector also forces nonzero smooth fixed vectors.
Otherwise the unit of the corner would act by zero. -/
theorem IsKPL2RightTranslationIsotypic.fixedVectors_ne_bot (hs : IsSmooth τ) :
    fixedVectors τ U.toSubgroup ≠ ⊥ := by
  intro hbot
  obtain ⟨x, hX, hn, hfix⟩ := hx
  have hz : ∀ v, Hecke.cornerAction μ τ hs U hU 1 v = (0 : ℂ) • v := by
    intro v
    apply Subtype.ext
    have h := (Hecke.cornerAction μ τ hs U hU 1 v).property
    rw [zero_smul]
    exact (show (Hecke.cornerAction μ τ hs U hU 1 v : V) ∈ (⊥ : Submodule ℂ V) from
      (le_of_eq hbot) h)
  have he := IsKPL2RightTranslationIsotypic.heckeOperator_scalar hν μ j hc U hU hi hs 1 0 hz hX hfix
  rw [zero_smul] at he
  exact hn ((kpLocalHeckeOperator_average hν μ j hc U hU hfix).symm.trans he)

end Langlands.KazhdanPatterson
