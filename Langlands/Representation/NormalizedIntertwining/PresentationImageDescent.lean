import Langlands.Representation.NormalizedIntertwining.CompactExtension
import Langlands.Representation.NormalizedIntertwining.AdjacentIntegralComparison

/-!
# Descent of a rational family through a target embedding

If the numerator of a rational family takes values in a family of embedded subrepresentations
and the embeddings are induced by one compact-chart map, the numerator descends with its
original denominator.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear HarmonicAnalysis Plancherel.UnramifiedOperatorFamily

universe uF uV

variable {p N : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData}
  {B B' C : BlockShape N}

namespace RationalFamily

variable {ι : Type} [Fintype ι] {π : Blocks.{uF, uV} T B}
  {π' : Blocks.{uF, uV} T B'} {ρ : Blocks.{uF, uV} T C}
  {θ : (ι → ℂ) → Fin B.length → ℂ} {θ' : (ι → ℂ) → Fin B'.length → ℂ}
  {η : (ι → ℂ) → Fin C.length → ℂ}

/-- Descend a rational presentation whose numerators land in the image of injective
intertwiners that are induced by one map on the compact charts. -/
theorem exists_imageDescent (Q : RationalFamily π ρ θ η)
    (E : ∀ t, InducedMap T B' π' (θ' t) ρ (η t))
    (e : CompactChart T B' π' →ₗ[ℂ] CompactChart T C ρ)
    (hE : ∀ t, Function.Injective (E t))
    (he : ∀ t (v : induced T B' π' (θ' t)),
      compactRestriction (E t v) = e (compactRestriction v))
    (hQ : ∀ t, LinearMap.range (Q.num t).toLinearMap ≤ LinearMap.range (E t).toLinearMap) :
    ∃ R : RationalFamily π π' θ θ', R.den = Q.den ∧
      (∀ t, (E t).comp (R.num t) = Q.num t) ∧
      (∀ t, (E t).comp (R.value t) = Q.value t) := by
  let := T.topology
  let Lnum (t : ι → ℂ) := (E t).toLinearMap.leftInverse.comp (Q.num t).toLinearMap
  have hLnum (t : ι → ℂ) (v : induced T B π (θ t)) : E t (Lnum t v) = Q.num t v := by
    obtain ⟨w, hw⟩ := hQ t (LinearMap.mem_range_self (Q.num t).toLinearMap v)
    change (E t).toLinearMap w = (Q.num t).toLinearMap v at hw
    change E t ((E t).toLinearMap.leftInverse ((Q.num t).toLinearMap v)) = Q.num t v
    rw [← hw, LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr (hE t))]
    exact hw
  let num (t : ι → ℂ) : InducedMap T B π (θ t) π' (θ' t) :=
    (Lnum t).intertwiningMap_of_isIntertwiningMap _ _ (by
      intro g v
      apply hE t
      rw [hLnum, (E t).isIntertwining, hLnum, (Q.num t).isIntertwining])
  let t₀ : ι → ℂ := 0
  let ι₀ : induced T B' π' (θ' t₀) →ₗ[ℂ] CompactChart T C ρ := e.comp compactRestriction
  have hι₀ : Function.Injective ι₀ := by
    intro v w h
    apply hE t₀
    apply compactRestriction_injective (η t₀)
    rw [he, he]
    exact h
  let L : CompactChart T C ρ →ₗ[ℂ] CompactChart T B' π' :=
    compactRestriction.comp ι₀.leftInverse
  have hL (t : ι → ℂ) (v : induced T B' π' (θ' t)) :
      L (e (compactRestriction v)) = compactRestriction v := by
    let v₀ := extendParameter v (θ' t₀)
    have hv₀ := compactRestriction_extendParameter v (θ' t₀)
    calc
      L (e (compactRestriction v)) = L (ι₀ v₀) := by
        change L (e (compactRestriction v)) = L (e (compactRestriction v₀))
        rw [hv₀]
      _ = compactRestriction v₀ := by
        change compactRestriction (ι₀.leftInverse (ι₀ v₀)) = compactRestriction v₀
        rw [LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hι₀)]
      _ = compactRestriction v := hv₀
  let R : RationalFamily π π' θ θ' :=
    { den := Q.den
      den_ne_zero := Q.den_ne_zero
      chartNumerator := fun χ => L.comp (Q.chartNumerator χ)
      chartNumerator_polynomial := Q.chartNumerator_polynomial.postcomp L
      num := num
      chart := by
        intro t v
        change compactRestriction (num t v) =
          L (Q.chartNumerator (parameterPoint T t) (compactRestriction v))
        rw [← Q.chart, ← hLnum, he, hL]
        rfl }
  refine ⟨R, rfl, ?_, ?_⟩
  · intro t
    exact Representation.IntertwiningMap.ext (LinearMap.ext (hLnum t))
  · intro t
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro v
    change E t ((Q.denAt t)⁻¹ • Lnum t v) = (Q.denAt t)⁻¹ • Q.num t v
    rw [map_smul, hLnum]

/-- Regularity and a nonzero value transfer across an image descent. -/
theorem isRegularAt_value_ne_zero_of_imageDescent
    {Q : RationalFamily π ρ θ η} {R : RationalFamily π π' θ θ'}
    {t : ι → ℂ} (E : InducedMap T B' π' (θ' t) ρ (η t))
    (hden : R.den = Q.den) (hvalue : E.comp (R.value t) = Q.value t)
    (hreg : Q.IsRegularAt t) (hne : Q.value t ≠ 0) :
    R.IsRegularAt t ∧ R.value t ≠ 0 := by
  refine ⟨by simpa only [IsRegularAt, denAt, hden] using hreg, ?_⟩
  intro hzero
  apply hne
  rw [← hvalue, hzero, Representation.IntertwiningMap.comp_zero]

end RationalFamily

end Langlands.NormalizedIntertwining
