import Langlands.Shimura.Unitary.KottwitzFixedPlaceNorm
import Langlands.Shimura.Unitary.KottwitzFrobeniusPlaces
import Langlands.Shimura.Unitary.KottwitzPrincipalSeries

/-! # Local norms at the finite places of the Harris CM type -/

noncomputable section

open NumberField IsDedekindDomain
open scoped NumberField Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.Shimura.KottwitzUnramified

open KottwitzDual Langlands.Global.AdelicFunctoriality

universe u v

variable {L : Type u} {F : Type v} [Field L] [NumberField L] [Field F] [NumberField F]
  [Algebra L F] {p : ℕ} [Fact p.Prime] (θ : ℂ →+* PadicAlgCl p)

/-- The prime of a Harris embedding as a place over the prime of its
restriction to a subfield. -/
def harrisPlaceOverRestriction (φ : F →+* ℂ) :
    FinitePlacesAbove F (harrisPlace p θ (φ.comp (algebraMap L F))).1 :=
  ⟨(harrisPlace p θ φ).1, by
    change (embeddingIdeal (harrisValuation p θ) φ).LiesOver
      (embeddingIdeal (harrisValuation p θ) (φ.comp (algebraMap L F)))
    infer_instance⟩

/-- Rational unramifiedness descends to the subfield. -/
theorem isUnramifiedAt_subfield
    (h : IsUnramifiedAt (rationalPrimePlace p) F) :
    IsUnramifiedAt (rationalPrimePlace p) L := by
  intro u
  let w := placeAbove F u.1
  letI : w.1.asIdeal.LiesOver u.1.asIdeal := w.2
  letI : u.1.asIdeal.LiesOver (rationalPrimePlace p).asIdeal := u.2
  let w₀ : FinitePlacesAbove F (rationalPrimePlace p) :=
    ⟨w.1, Ideal.LiesOver.trans w.1.asIdeal u.1.asIdeal (rationalPrimePlace p).asIdeal⟩
  have hdvd := Ideal.ramificationIdx_below_dvd (R := 𝓞 ℚ) u.1.asIdeal w.1.asIdeal
  exact Nat.dvd_one.mp ((h w₀) ▸ hdvd)

/-- The local degree at the prime of the embedding over the prime of its
restriction is the ratio of the two rational residue degrees at an
unramified rational prime. -/
theorem localDegree_harrisPlaceOverRestriction (φ : F →+* ℂ)
    (h : IsUnramifiedAt (rationalPrimePlace p) F) :
    let u := harrisPlace p θ (φ.comp (algebraMap L F))
    let w := harrisPlaceOverRestriction (L := L) θ φ
    letI : w.1.asIdeal.LiesOver u.1.asIdeal := w.2
    Module.finrank (u.1.adicCompletion L) (w.1.adicCompletion F) =
      inertiaDegree (harrisPlace p θ φ) / inertiaDegree u := by
  dsimp only
  let u := harrisPlace p θ (φ.comp (algebraMap L F))
  let w := harrisPlace p θ φ
  letI : w.1.asIdeal.LiesOver u.1.asIdeal :=
    (harrisPlaceOverRestriction (L := L) θ φ).2
  change Module.finrank (u.1.adicCompletion L) (w.1.adicCompletion F) =
    inertiaDegree w / inertiaDegree u
  rw [localDegree_eq u.1 w.1, ramificationIdx_under_eq_one (E := L) w (h w), one_mul]
  change w.1.asIdeal.inertiaDeg (𝓞 L) =
    w.1.asIdeal.inertiaDeg (𝓞 ℚ) / u.1.asIdeal.inertiaDeg (𝓞 ℚ)
  rw [Ideal.inertiaDeg_tower (R := 𝓞 ℚ) u.1.asIdeal w.1.asIdeal,
    Nat.mul_div_cancel_left _ (u.1.asIdeal.inertiaDeg_pos (𝓞 ℚ))]

variable [IsTotallyComplex L] [IsTotallyComplex F]

/-- The local norm of the rational prime unit is the prime unit to a power
equal to that relative degree. -/
theorem localUnitNorm_primeUnit_harrisPlaceOverRestriction (φ : F →+* ℂ)
    (h : IsUnramifiedAt (rationalPrimePlace p) F) :
    let u := harrisPlace p θ (φ.comp (algebraMap L F))
    let w := harrisPlaceOverRestriction (L := L) θ φ
    letI : w.1.asIdeal.LiesOver u.1.asIdeal := w.2
    FiniteExtension.localUnitNorm u.1 w.1 (primeUnit (rationalPrimePlace p) (harrisPlace p θ φ)) =
      primeUnit (rationalPrimePlace p) u ^ (inertiaDegree (harrisPlace p θ φ) / inertiaDegree u) := by
  dsimp only
  let u := harrisPlace p θ (φ.comp (algebraMap L F))
  let w := harrisPlace p θ φ
  letI : w.1.asIdeal.LiesOver u.1.asIdeal :=
    (harrisPlaceOverRestriction (L := L) θ φ).2
  let x := primeUnit (rationalPrimePlace p) u
  apply Units.ext
  have hx : FiniteExtension.completionMap u.1 w.1 (x : u.1.adicCompletion L) =
    (primeUnit (rationalPrimePlace p) w : w.1.adicCompletion F) := by
    exact map_natCast (FiniteExtension.completionMap u.1 w.1) (residuePrime (rationalPrimePlace p))
  change FiniteExtension.localNorm u.1 w.1 (primeUnit (rationalPrimePlace p) w) =
    (x : u.1.adicCompletion L) ^ (inertiaDegree w / inertiaDegree u)
  have hdeg : Module.finrank (u.1.adicCompletion L) (w.1.adicCompletion F) =
      inertiaDegree w / inertiaDegree u :=
    localDegree_harrisPlaceOverRestriction (L := L) θ φ h
  rw [← hx, FiniteExtension.localNorm_algebraMap, hdeg]

open Classical in
/-- The residue degree of the selected quadratic place is two when its
conjugate is the same place and one when there are two places. -/
theorem inertiaDegree_harrisPlace_quadratic [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    (τ : L →+* ℂ) (h : IsUnramifiedAt (rationalPrimePlace p) L) :
    inertiaDegree (harrisPlace p θ τ) =
      if harrisPlace p θ (ComplexEmbedding.conjugate τ) = harrisPlace p θ τ then 2 else 1 := by
  classical
  let u := harrisPlace p θ τ
  split_ifs with he
  · have hu (w : FinitePlacesAbove L (rationalPrimePlace p)) : w = u := by
      obtain ⟨ψ, rfl⟩ := harrisPlace_surjective p θ w
      rcases eq_or_eq_conjugate_of_quadratic ψ τ with rfl | rfl
      · rfl
      · exact he
    letI : Unique (FinitePlacesAbove L (rationalPrimePlace p)) := ⟨⟨u⟩, hu⟩
    have hs := finitePlacesAbove_sum_ramification_inertia (L := L) (rationalPrimePlace p)
    rw [Finset.univ_unique, Finset.sum_singleton] at hs
    change u.1.asIdeal.ramificationIdx (𝓞 ℚ) * inertiaDegree u = Module.finrank ℚ L at hs
    rw [h u, one_mul, Algebra.IsQuadraticExtension.finrank_eq_two] at hs
    exact hs
  · have hne : harrisPrime p θ τ ≠ harrisPrime p θ (ComplexEmbedding.conjugate τ) :=
      fun hp => he (Subtype.ext hp.symm)
    letI : u.1.asIdeal.LiesOver (rationalPrimePlace p).asIdeal := u.2
    have hdeg : Module.finrank ((rationalPrimePlace p).adicCompletion ℚ) (u.1.adicCompletion L) =
      1 := Algebra.finrank_eq_one_iff_bijective_algebraMap.mpr (harrisPlace_bijective p θ τ hne)
    rw [localDegree_eq, h u, one_mul] at hdeg
    exact hdeg

end Langlands.Shimura.KottwitzUnramified
