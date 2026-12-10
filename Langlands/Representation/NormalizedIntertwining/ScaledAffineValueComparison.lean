import Langlands.Representation.NormalizedIntertwining.AffineParameterPullback
import Langlands.Representation.NormalizedIntertwining.SubblockUnnormalizedComparison
import Langlands.Representation.NormalizedIntertwining.SegmentReversalNormalization
import Langlands.Representation.NormalizedIntertwining.CocycleAnalytic

/-!
# Comparison of regular scaled values along affine parameters

An intertwining square on a nonempty open set passes to regular values of
scaled presentations along a fixed affine parameter map. The two sides use
fixed maps on compact charts, so the equality follows by analytic continuation
of their cleared numerators.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear

universe uF uV

set_option maxHeartbeats 1000000 in
/-- The value square for regular scalings of two rational families, using the
same scalar on the common parameter space. -/
def ScaledAffineValueComparisonStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData} {N : ℕ}
    {ι κ : Type} [Fintype ι] [Fintype κ]
    {C C' B B' : BlockShape N}
    {π : Blocks.{uF, uV} T C} {π' : Blocks.{uF, uV} T C'}
    {ρ : Blocks.{uF, uV} T B} {ρ' : Blocks.{uF, uV} T B'}
    {θ : (ι → ℂ) → Fin C.length → ℂ} {θ' : (ι → ℂ) → Fin C'.length → ℂ}
    {η : (κ → ℂ) → Fin B.length → ℂ} {η' : (κ → ℂ) → Fin B'.length → ℂ}
    (f : κ → ι) (v : κ → ℂ),
    let u := affineExponents f v
    ∀ (P Q : RationalFamily π π' θ θ') (R V : RationalFamily ρ ρ' η η')
      (c : (κ → ℂ) → ℂ)
      (E : ∀ t, InducedMap T C π (θ t) ρ (η (u t)))
      (D : ∀ t, InducedMap T C' π' (θ' t) ρ' (η' (u t)))
      (Ec : CompactChart T C π →ₗ[ℂ] CompactChart T B ρ)
      (Dc : CompactChart T C' π' →ₗ[ℂ] CompactChart T B' ρ'),
      (∀ t (x : induced T C π (θ t)), compactRestriction (E t x) = Ec (compactRestriction x)) →
      (∀ t (x : induced T C' π' (θ' t)), compactRestriction (D t x) = Dc (compactRestriction x)) →
      (∀ t, P.denAt t • Q.num t = (Q.denAt t * c (u t)) • P.num t) →
      (∀ w, R.denAt w • V.num w = (V.denAt w * c w) • R.num w) →
      ∀ {U : Set (ι → ℂ)}, IsOpen U → U.Nonempty →
      (∀ t ∈ U, P.IsRegularAt t ∧ R.IsRegularAt (u t) ∧
        (D t).comp (P.value t) = (R.value (u t)).comp (E t)) →
      ∀ {s : ι → ℂ}, Q.IsRegularAt s → V.IsRegularAt (u s) →
      (D s).comp (Q.value s) = (V.value (u s)).comp (E s)

set_option maxHeartbeats 2800000 in
set_option backward.isDefEq.respectTransparency.types false in
theorem scaledAffineValueComparison : ScaledAffineValueComparisonStatement.{uF, uV} := by
  intro p _ F T N ι κ _ _ C C' B B' π π' ρ ρ' θ θ' η η' f v u P Q R V c E D Ec Dc
    hE hD hQ hV U hU hUne hSquare s hsQ hsV
  let L := Q.postcompChart D Dc hD
  let H := RationalFamily.affinePullback f V v (η := θ) (η' := fun t => η' (u t)) E
    (fun t => Representation.IntertwiningMap.id _) Ec LinearMap.id hE
    (fun _ _ => rfl) ⟨s, hsV⟩
  have hLval (t : ι → ℂ) : L.value t = (D t).comp (Q.value t) := by
    change (Q.denAt t)⁻¹ • (D t).comp (Q.num t) = (D t).comp (Q.value t)
    rw [RationalFamily.value, Representation.IntertwiningMap.comp_smul]
  have hHval (t : ι → ℂ) : H.value t = (V.value (u t)).comp (E t) :=
    RationalFamily.affinePullback_value f V v _ _ _ _ _ _ _ t
  have hHden (t : ι → ℂ) : H.denAt t = V.denAt (u t) :=
    RationalFamily.affinePullback_denAt f V v _ _ _ _ _ _ _ t
  have hopenL := (isEntire_regularEval T L.den).isOpen_ne_zero
  have hdenseL := (isEntire_regularEval T L.den).dense_ne_zero L.den_ne_zero
  have hopenH := (isEntire_regularEval T H.den).isOpen_ne_zero
  have hdenseH := (isEntire_regularEval T H.den).dense_ne_zero H.den_ne_zero
  let W := {t | L.IsRegularAt t} ∩ {t | H.IsRegularAt t}
  have hopen : IsOpen W := hopenL.inter hopenH
  have hdense : Dense W := hdenseL.inter_of_isOpen_left hdenseH hopenL
  obtain ⟨t₀, ht₀⟩ := hdense.inter_open_nonempty U hU hUne
  have hCross := L.cross_eq_of_eventuallyEq H (t₀ := t₀) (by
    filter_upwards [(hU.inter hopen).mem_nhds ht₀] with t ht
    obtain ⟨hp, hr, hcomm⟩ := hSquare t ht.1
    have hl : L.IsRegularAt t := ht.2.1
    have hh : H.IsRegularAt t := ht.2.2
    have hqt : Q.IsRegularAt t := hl
    have hvt : V.IsRegularAt (u t) := by
      change H.denAt t ≠ 0 at hh
      rw [hHden] at hh
      exact hh
    have hqv := RationalFamily.value_eq_smul_of_normalizing_relation
      (by simpa only [one_mul] using hQ t) one_ne_zero hqt hp
    have hvv := RationalFamily.value_eq_smul_of_normalizing_relation
      (by simpa only [one_mul] using hV (u t)) one_ne_zero hvt hr
    refine ⟨hl, ht.2.2, ?_⟩
    rw [hLval, hHval, hqv, hvv, div_one, Representation.IntertwiningMap.comp_smul,
      Representation.IntertwiningMap.smul_comp, hcomm])
  have hsH : H.IsRegularAt s := by
    change H.denAt s ≠ 0
    rw [hHden]
    exact hsV
  have hv := L.value_eq_of_cross_eq H (hCross s) hsQ hsH
  exact (hLval s).symm.trans (hv.trans (hHval s))

end Langlands.NormalizedIntertwining
