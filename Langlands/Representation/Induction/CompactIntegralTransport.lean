import Langlands.Representation.Induction.CompactAutomorphismIntegralProof

/-! # Coefficient transport through the compact quotient integral -/

noncomputable section

open MeasureTheory MeasureTheory.Measure

namespace Langlands.QuotientIntegration

section Periodic

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]

private def iterateAutomorphism (α : G ≃ₜ* G) : ℕ → G ≃ₜ* G
  | 0 => ContinuousMulEquiv.refl G
  | k + 1 => α.trans (iterateAutomorphism α k)

/-- A periodic automorphism has trivial Haar modulus. -/
theorem haarChar_eq_one_of_periodic (α : G ≃ₜ* G) {m : ℕ} (hm : m ≠ 0)
    (hperiod : ∀ g, (⇑α)^[m] g = g) :
    mulEquivHaarChar α = 1 := by
  have hiter (k : ℕ) (x : G) : iterateAutomorphism α k x = (⇑α)^[k] x := by
    induction k generalizing x with
    | zero => rfl
    | succ k ih => exact ih (α x)
  have hpow (k : ℕ) : mulEquivHaarChar (iterateAutomorphism α k) =
      mulEquivHaarChar α ^ k := by
    induction k with
    | zero => exact mulEquivHaarChar_refl
    | succ k ih =>
      change mulEquivHaarChar (α.trans (iterateAutomorphism α k)) = _
      rw [mulEquivHaarChar_trans, ih, pow_succ']
  have he : iterateAutomorphism α m = ContinuousMulEquiv.refl G :=
    DFunLike.ext _ _ fun x => (hiter m x).trans (hperiod x)
  have h := hpow m
  rw [he, mulEquivHaarChar_refl] at h
  exact (pow_eq_one_iff_of_nonneg (show 0 ≤ mulEquivHaarChar α by positivity) hm).mp h.symm

end Periodic

section Compatible

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G]
  (H : Subgroup G) (hH : IsClosed (H : Set G))
  [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H]
  [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
  {μG : Measure G} {μH : Measure H} {ν : Measure (LeftQuotient H)}
  [IsHaarMeasure μG] [μG.Regular] [IsHaarMeasure μH] [μH.Regular] [IsMulRightInvariant μH]

include hH in
/-- A periodic automorphism preserves every compatible quotient measure. -/
theorem IsCompatible.measurePreserving_quotientAutomorphism_of_periodic
    (hν : IsCompatible H μG μH ν) (α : G ≃ₜ* G) (hα : ∀ g, α g ∈ H ↔ g ∈ H)
    {m : ℕ} (hm : m ≠ 0) (hperiod : ∀ g, (⇑α)^[m] g = g) :
    MeasurePreserving (quotientAutomorphism H α hα) ν ν := by
  let β := subgroupAutomorphism H α hα
  have hβ : Function.Semiconj (H.subtype : H → G) (⇑β) (⇑α) := fun _ => rfl
  have hperiodβ (x : H) : (⇑β)^[m] x = x :=
    Subtype.ext ((hβ.iterate_right m x).trans (hperiod x))
  refine ⟨(quotientAutomorphism H α hα).continuous.measurable, ?_⟩
  rw [hν.map_quotientAutomorphism H hH α hα, haarChar_eq_one_of_periodic α hm hperiod,
    haarChar_eq_one_of_periodic β hm hperiodβ]
  simp

end Compatible

end Langlands.QuotientIntegration

namespace Langlands.Induction

open QuotientIntegration HarmonicAnalysis

universe uG uV uW

variable {G : Type uG} [Group G] [TopologicalSpace G]
  {V : Type uV} [AddCommGroup V] [Module ℂ V]
  {W : Type uW} [AddCommGroup W] [Module ℂ W]
  (H : Subgroup G) (α : G ≃ₜ* G) (hα : ∀ g, α g ∈ H ↔ g ∈ H)
  {ρ : Representation ℂ H V} {τ : Representation ℂ H W}

/-- A coefficient intertwiner into the pulled-back action induces a map on
the original coinvariant spaces. -/
def transportCoefficientCoinvariants
    (T : ρ.IntertwiningMap (automorphismInducing H α hα τ)) :
    Representation.Coinvariants ρ →ₗ[ℂ] Representation.Coinvariants τ :=
  (automorphismCoinvariantsEquiv H α hα τ).toLinearMap.comp
    (Representation.Coinvariants.map ρ _ T)

@[simp] theorem transportCoefficientCoinvariants_mk
    (T : ρ.IntertwiningMap (automorphismInducing H α hα τ)) (v : V) :
    transportCoefficientCoinvariants H α hα T (Representation.Coinvariants.mk ρ v) =
      Representation.Coinvariants.mk τ (T v) := rfl

variable [IsTopologicalGroup G]
  [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
  (ν : Measure (LeftQuotient H)) [IsFiniteMeasureOnCompacts ν]

/-- If the quotient measure is preserved, integration intertwines transport of
the argument and the coefficient values. -/
theorem compactCoinvariantIntegral_transport
    (hν : MeasurePreserving (quotientAutomorphism H α hα) ν ν)
    (T : ρ.IntertwiningMap (automorphismInducing H α hα τ))
    (f : CompactFunctions H ρ) (f' : CompactFunctions H τ)
    (hf : ∀ g, eval H τ f'.val (α g) = T (eval H ρ f.val g)) :
    compactCoinvariantIntegral H τ ν f' =
      transportCoefficientCoinvariants H α hα T (compactCoinvariantIntegral H ρ ν f) := by
  let L := transportCoefficientCoinvariants H α hα T
  let e := quotientAutomorphism H α hα
  have hsimple :
      (quotientCoinvariantSimple H τ f').comp e hν.measurable =
        (quotientCoinvariantSimple H ρ f).map L := by
    ext q
    induction q using Quotient.inductionOn with
    | h g =>
      change Representation.Coinvariants.mk τ (eval H τ f'.val (α g)) =
        L (Representation.Coinvariants.mk ρ (eval H ρ f.val g))
      rw [hf]
      rfl
  rw [compactCoinvariantIntegral_apply, compactCoinvariantIntegral_apply]
  rw [← AlgebraicIntegral.integral_comp_measurePreserving _ e hν, hsimple]
  exact AlgebraicIntegral.integral_linearMap _
    (quotientCoinvariantSimple_finMeasSupp H ρ ν f) L

end Langlands.Induction
