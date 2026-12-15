import Langlands.BaseChange.CyclicInductionCentralFourier
import Langlands.BaseChange.EllipticTraceDetermination

/-! # From discrete series trace limits to elliptic orbital pairings -/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis JacquetLanglands Plancherel Filter _root_.Topology
open scoped Classical

universe u w

section

variable {X : Type*} [MeasurableSpace X] (μ : Measure X) (g : ℕ → X → ℂ)

private def vanishingPairings : Submodule ℂ (X → ℂ) where
  carrier := {f | (∀ j, Integrable (fun x => g j x * f x) μ) ∧
    Tendsto (fun j => ∫ x, g j x * f x ∂μ) atTop (𝓝 0)}
  zero_mem' := by simp
  add_mem' := by
    rintro a b ⟨ha,ha'⟩ ⟨hb,hb'⟩
    constructor
    · intro j
      simp only [Pi.add_apply, mul_add]
      exact (ha j).add (hb j)
    · simp only [Pi.add_apply, mul_add, integral_add (ha _) (hb _)]
      simpa only [add_zero] using ha'.add hb'
  smul_mem' := by
    rintro c a ⟨ha,ha'⟩
    constructor
    · intro j
      simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm (g j _)]
      exact (ha j).const_mul c
    · simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm (g _ _), integral_const_mul]
      simpa only [mul_zero] using ha'.const_mul c

private theorem vanishingPairings_congr {a b : X → ℂ} (ha : a ∈ vanishingPairings μ g)
    (hab : ∀ j x, g j x ≠ 0 → a x = b x) : b ∈ vanishingPairings μ g := by
  have he (j : ℕ) : (fun x => g j x * b x) = fun x => g j x * a x := by
    funext x
    by_cases hx : g j x = 0
    · simp [hx]
    · rw [hab j x hx]
  change (∀ j, Integrable (fun x => g j x * b x) μ) ∧ _
  simp only [he]
  exact ha

end

/-- If all discrete series traces tend to zero for tests on the elliptic
    degree-zero locus, then the pairings with orbital integrals of fixed tests
    on that same locus tend to zero. -/
def CyclicInductionEllipticPairing : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (n : ℕ), 0 < n →
    letI : MeasurableSpace (GeneralLinear n F) := borel _
    haveI : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
    haveI := LocalFieldTopology.generalLinear_t2Space F n
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F n
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
    letI := centralQuotientMeasurableSpace F n
    ∀ (μ : Measure (GeneralLinear n F)) [μ.IsHaarMeasure]
      (μZ : Measure (Subgroup.center (GeneralLinear n F))) [μZ.IsHaarMeasure]
      (μQ : Measure (GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F))) [μQ.IsHaarMeasure]
      (g : ℕ → SchwartzBruhat (GeneralLinear n F)),
      (∀ j x, g j x ≠ 0 → IsRegularElliptic x ∧ (determinantOrder F n x).toAdd = 0) →
      (∀ {V : Type w} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ (GeneralLinear n F) V)
        (hρ : IsSquareIntegrable ρ), ρ.IsIrreducible →
        Tendsto (fun j => Character.distribution μ ρ hρ.isAdmissible (g j)) atTop (𝓝 0)) →
      ∀ h : SchwartzBruhat (GeneralLinear n F),
      (∀ x, h x ≠ 0 → IsRegularElliptic x ∧ (determinantOrder F n x).toAdd = 0) →
      Tendsto (fun j => ∫ x, g j x * star (∫ q, h (Quotient.out q * x * (Quotient.out q)⁻¹) ∂μQ) ∂μ)
        atTop (𝓝 0)

theorem cyclicInductionEllipticPairing : CyclicInductionEllipticPairing.{u,w} := by
  intro F _ _ _ _ _ n hn
  let _ : MeasurableSpace (GeneralLinear n F) := borel _
  have _ : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
  have := LocalFieldTopology.generalLinear_t2Space F n
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
  let _ := centralQuotientMeasurableSpace F n
  have := centralQuotientBorelSpace F n
  intro μ _ μZ _ μQ _ g hg ht h hh
  let P := vanishingPairings μ (fun j x => g j x)
  obtain ⟨ι,hi,χ,c,hc,hχ,hs⟩ := exists_centralOrbitalAverage_sum F n hn μZ μQ h
    (fun x hx => by_contra fun h' => hx (hh x h').2)
  have hiP (i : ι) : (fun x => star (centralOrbitalAverage (χ i) μZ μQ h x)) ∈ P := by
    obtain ⟨k,V,_,_,ρ,hρ,a,hirr,_,hexp⟩ := ellipticSupportedOrbitalCharacterExpansion.{u,w}
      F n hn (χ i) (hχ i) μZ μQ h (fun x hx => (hh x hx).1)
    choose Θ hΘ hloc using fun l => characterLocalIntegrability F n (ρ l) (hρ l).isAdmissible (hirr l)
    have hP (l : Fin k) : Θ l ∈ P := by
      obtain ⟨hint,heq⟩ := hΘ l μ
      constructor
      · exact fun j => hint.integrable_smul_left_of_hasCompactSupport (g j).continuous
          (g j).hasCompactSupport
      · simpa only [heq] using ht (ρ l) (hρ l) (hirr l)
    refine vanishingPairings_congr _ _ (P.sum_mem (t := Finset.univ)
      (fun l _ => P.smul_mem (star (a l)) (hP l))) ?_
    intro j x hx
    have he := (hg j x hx).1
    have hx' : centralOrbitalAverage (χ i) μZ μQ h x = ∑ l, a l * star (Θ l x) :=
      hexp x he (fun l => Θ l x) fun l => (hΘ l).hasCharacterValue (hloc l x he.isRegularSemisimple)
    simp only [hx', star_sum, star_mul, star_star, Finset.sum_apply, Pi.smul_apply, smul_eq_mul,
      mul_comm]
  have hP : (fun x => star (∫ q, h (Quotient.out q * x * (Quotient.out q)⁻¹) ∂μQ)) ∈ P := by
    refine vanishingPairings_congr _ _ (P.smul_mem (star c)⁻¹
      (P.sum_mem (t := Finset.univ) (fun i _ => hiP i))) ?_
    intro j x hx
    obtain ⟨he,hd⟩ := hg j x hx
    simp only [Pi.smul_apply, smul_eq_mul, Finset.sum_apply, ← star_sum, hs x he hd, star_mul]
    rw [mul_comm _ (star c), inv_mul_cancel_left₀ (star_ne_zero.mpr hc)]
  exact hP.2

end Langlands.BaseChange
