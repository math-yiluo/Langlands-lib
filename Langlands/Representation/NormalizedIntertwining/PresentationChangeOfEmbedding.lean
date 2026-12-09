import Langlands.Representation.NormalizedIntertwining.PresentationImageDescent

/-! Change a source embedding in a restricted intertwining presentation. -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear

universe uF uV

variable {p N : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData}
  {B C D : BlockShape N} {ι : Type} [Fintype ι]
  {π : Blocks.{uF, uV} T B} {ξ : Blocks.{uF, uV} T C} {ρ : Blocks.{uF, uV} T D}
  {θ : (ι → ℂ) → Fin B.length → ℂ} {η : (ι → ℂ) → Fin C.length → ℂ}
  {ζ : (ι → ℂ) → Fin D.length → ℂ}

variable (E G : ∀ t, InducedMap T B π (θ t) ξ (η t))
  (Ec Gc : CompactChart T B π →ₗ[ℂ] CompactChart T C ξ)
  (hEc : ∀ t (v : induced T B π (θ t)),
    compactRestriction (E t v) = Ec (compactRestriction v))
  (hGc : ∀ t (v : induced T B π (θ t)),
    compactRestriction (G t v) = Gc (compactRestriction v))

include hEc hGc

omit [Fintype ι] in
/-- Inclusion of the images of two chart-compatible maps at one parameter
implies the same inclusion at every parameter. -/
theorem range_subset_of_compactChart {s : ι → ℂ}
    (hs : Set.range (G s) ⊆ Set.range (E s)) (t : ι → ℂ) :
    Set.range (G t) ⊆ Set.range (E t) := by
  rintro _ ⟨v, rfl⟩
  let v₀ := extendParameter v (θ s)
  obtain ⟨w₀, hw₀⟩ := hs (Set.mem_range_self v₀)
  refine ⟨extendParameter w₀ (θ t), compactRestriction_injective (η t) ?_⟩
  have h := congrArg (compactRestriction (π := ξ) (s := η s)) hw₀
  change compactRestriction (E s w₀) = compactRestriction (G s v₀) at h
  rw [hEc s, hGc s, compactRestriction_extendParameter] at h
  change compactRestriction (E t (extendParameter w₀ (θ t))) =
    compactRestriction (G t v)
  rw [hEc t, hGc t, compactRestriction_extendParameter]
  exact h

omit [Fintype ι] in
set_option maxHeartbeats 1500000 in
/-- Two source embeddings with fixed compact charts and equal images at one
parameter induce a surjective change of realization with a fixed chart map. -/
theorem exists_changeOfEmbedding {s : ι → ℂ}
    (hE : ∀ t, Function.Injective (E t))
    (hs : Set.range (G s) = Set.range (E s)) :
    ∃ (U : ∀ t, InducedMap T B π (θ t) π (θ t))
      (Uc : CompactChart T B π →ₗ[ℂ] CompactChart T B π),
      (∀ t v, E t (U t v) = G t v) ∧ (∀ t, Function.Surjective (U t)) ∧
      ∀ t v, compactRestriction (U t v) = Uc (compactRestriction v) := by
  let := T.topology
  let f (t : ι → ℂ) := (E t).toLinearMap.leftInverse.comp (G t).toLinearMap
  have hf (t : ι → ℂ) (v : induced T B π (θ t)) : E t (f t v) = G t v := by
    obtain ⟨w, hw⟩ := range_subset_of_compactChart E G Ec Gc hEc hGc hs.le t
      (Set.mem_range_self v)
    change (E t).toLinearMap w = (G t).toLinearMap v at hw
    change E t ((E t).toLinearMap.leftInverse ((G t).toLinearMap v)) = G t v
    rw [← hw, LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr (hE t))]
    exact hw
  let U (t : ι → ℂ) : InducedMap T B π (θ t) π (θ t) :=
    (f t).intertwiningMap_of_isIntertwiningMap _ _ (by
      intro g v
      apply hE t
      rw [hf, (E t).isIntertwining, hf, (G t).isIntertwining])
  let j : induced T B π (θ s) →ₗ[ℂ] CompactChart T C ξ := Ec.comp compactRestriction
  have hj : Function.Injective j := by
    intro v w h
    apply hE s
    apply compactRestriction_injective (η s)
    rw [hEc, hEc]
    exact h
  let L : CompactChart T C ξ →ₗ[ℂ] CompactChart T B π :=
    compactRestriction.comp j.leftInverse
  have hL (t : ι → ℂ) (v : induced T B π (θ t)) :
      L (Ec (compactRestriction v)) = compactRestriction v := by
    let v₀ := extendParameter v (θ s)
    have hv₀ := compactRestriction_extendParameter v (θ s)
    calc
      L (Ec (compactRestriction v)) = L (j v₀) := by
        change L (Ec (compactRestriction v)) = L (Ec (compactRestriction v₀))
        rw [hv₀]
      _ = compactRestriction v₀ := by
        change compactRestriction (j.leftInverse (j v₀)) = compactRestriction v₀
        rw [LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hj)]
      _ = compactRestriction v := hv₀
  refine ⟨U, L.comp Gc, hf, ?_, ?_⟩
  · intro t v
    obtain ⟨w, hw⟩ := range_subset_of_compactChart G E Gc Ec hGc hEc hs.ge t
      (Set.mem_range_self v)
    exact ⟨w, hE t ((hf t w).trans hw)⟩
  · intro t v
    have h := congrArg (compactRestriction (π := ξ) (s := η t)) (hf t v)
    rw [hEc t, hGc t] at h
    change compactRestriction (f t v) = L (Gc (compactRestriction v))
    rw [← h, hL]

set_option maxHeartbeats 1600000 in
/-- Precompose a presentation by the change of source realization.
Regularity and nonvanishing are preserved, and comparison with an ambient
numerator can use the new source embedding. -/
theorem RationalFamily.exists_precomp_changeOfEmbedding
    (Q : RationalFamily π ρ θ ζ) {s : ι → ℂ}
    (hE : ∀ t, Function.Injective (E t))
    (hs : Set.range (G s) = Set.range (E s)) :
    ∃ R : RationalFamily π ρ θ ζ, R.den = Q.den ∧
      (∀ t v, ∃ w, E t w = G t v ∧ R.num t v = Q.num t w) ∧
      (Q.IsRegularAt s → Q.value s ≠ 0 → R.IsRegularAt s ∧ R.value s ≠ 0) := by
  let := T.topology
  obtain ⟨U, Uc, hU, hsurj, hchart⟩ := exists_changeOfEmbedding E G Ec Gc hEc hGc hE hs
  let R : RationalFamily π ρ θ ζ :=
    { den := Q.den
      den_ne_zero := Q.den_ne_zero
      chartNumerator := fun χ => (Q.chartNumerator χ).comp Uc
      chartNumerator_polynomial := Q.chartNumerator_polynomial.precomp Uc
      num := fun t => (Q.num t).comp (U t)
      chart := by
        intro t v
        change compactRestriction (Q.num t (U t v)) =
          Q.chartNumerator (parameterPoint T t) (Uc (compactRestriction v))
        rw [← hchart, Q.chart] }
  refine ⟨R, rfl, fun t v => ⟨U t v, hU t v, rfl⟩, ?_⟩
  intro hreg hQ
  refine ⟨hreg, ?_⟩
  intro hzero
  apply hQ
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro w
  obtain ⟨v, rfl⟩ := hsurj s w
  exact congrArg (fun A : InducedMap T B π (θ s) ρ (ζ s) => A v) hzero

set_option maxHeartbeats 1500000 in
/-- Equality of the images of two chart-compatible realizations lets one
transport a regular nonzero restriction to the second realization. -/
theorem RationalFamily.exists_restriction_changeOfEmbedding
    (P : RationalFamily ξ ρ η ζ) (Q : RationalFamily π ρ θ ζ) {s : ι → ℂ}
    (hE : ∀ t, Function.Injective (E t)) (hs : (G s).range = (E s).range)
    (hPQ : ∀ t (v : induced T B π (θ t)) (g : GeneralLinear N F.Carrier),
      P.denAt t • inducedEval (π := ρ) (s := ζ t) (Q.num t v) g =
        Q.denAt t • inducedEval (π := ρ) (s := ζ t) (P.num t (E t v)) g)
    (hreg : Q.IsRegularAt s) (hQ : Q.value s ≠ 0) :
    ∃ R : RationalFamily π ρ θ ζ,
      (∀ t (v : induced T B π (θ t)) (g : GeneralLinear N F.Carrier),
        P.denAt t • inducedEval (π := ρ) (s := ζ t) (R.num t v) g =
          R.denAt t • inducedEval (π := ρ) (s := ζ t) (P.num t (G t v)) g) ∧
      R.IsRegularAt s ∧ R.value s ≠ 0 := by
  have hs' : Set.range (G s) = Set.range (E s) := by
    apply Set.ext
    intro v
    change v ∈ (G s).range ↔ v ∈ (E s).range
    rw [hs]
  obtain ⟨R, hden, hnum, hR⟩ := Q.exists_precomp_changeOfEmbedding E G Ec Gc hEc hGc hE hs'
  refine ⟨R, ?_, hR hreg hQ⟩
  intro t v g
  obtain ⟨w, hw, hnum'⟩ := hnum t v
  have hden' : R.denAt t = Q.denAt t := congrArg (fun d => regularEval T d t) hden
  rw [hden', hnum', ← hw]
  exact hPQ t w g

end Langlands.NormalizedIntertwining
