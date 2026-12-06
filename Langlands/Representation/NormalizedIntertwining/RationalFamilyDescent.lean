import Langlands.Representation.NormalizedIntertwining.RestrictedCocycle
import Mathlib.Algebra.Module.Projective
import Mathlib.LinearAlgebra.Isomorphisms

/-!
# Descent through a surjection on compact pictures

A rational intertwining family that factors through a surjective intertwiner
with constant compact-chart map on a nonempty open set descends with its
original denominator. This gives a regular presentation on the image of the
segment reversal from a regular presentation before passage to that image.
-/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Plancherel.UnramifiedOperatorFamily

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} {T : F.TopologicalData}
  {ι : Type} [Fintype ι] {N : ℕ}
  {B₀ B₁ B₂ : BlockShape N}
  {π₀ : Blocks.{uF, uV} T B₀} {π₁ : Blocks.{uF, uV} T B₁} {π₂ : Blocks.{uF, uV} T B₂}
  {θ₀ : (ι → ℂ) → Fin B₀.length → ℂ} {θ₁ : (ι → ℂ) → Fin B₁.length → ℂ}
  {θ₂ : (ι → ℂ) → Fin B₂.length → ℂ}

omit [Fintype ι] in
/-- A surjective family with constant compact chart has a fixed chart right inverse
on the restrictions of actual induced functions. -/
private theorem exists_chartRightInverse
    (D : ∀ t, InducedMap T B₀ π₀ (θ₀ t) π₁ (θ₁ t))
    (hD : ∀ t, Function.Surjective (D t))
    (d : CompactChart T B₀ π₀ →ₗ[ℂ] CompactChart T B₁ π₁)
    (hd : ∀ t f, compactRestriction (D t f) = d (compactRestriction f)) :
    ∃ ℓ : CompactChart T B₁ π₁ →ₗ[ℂ] CompactChart T B₀ π₀,
      ∀ t (z : induced T B₁ π₁ (θ₁ t)),
        ∃ f : induced T B₀ π₀ (θ₀ t),
          compactRestriction f = ℓ (compactRestriction z) ∧ D t f = z := by
  let t₀ : ι → ℂ := 0
  let R : induced T B₁ π₁ (θ₁ t₀) →ₗ[ℂ] CompactChart T B₁ π₁ := compactRestriction
  obtain ⟨L, hL⟩ := R.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr (compactRestriction_injective (θ₁ t₀)))
  let D₀ := (D t₀).toLinearMap
  obtain ⟨S, hS⟩ := D₀.exists_rightInverse_of_surjective
    (LinearMap.range_eq_top.mpr (hD t₀))
  refine ⟨compactRestriction.comp (S.comp L), ?_⟩
  intro t z
  let z₀ := extendParameter z (θ₁ t₀)
  let f := extendParameter (S z₀) (θ₀ t)
  have hz₀ := compactRestriction_extendParameter z (θ₁ t₀)
  have hf := compactRestriction_extendParameter (S z₀) (θ₀ t)
  have hLz : L (compactRestriction z₀) = z₀ := LinearMap.congr_fun hL z₀
  have hSz : D t₀ (S z₀) = z₀ := LinearMap.congr_fun hS z₀
  refine ⟨f, ?_, compactRestriction_injective (θ₁ t) ?_⟩
  · rw [hf, ← hz₀]
    change compactRestriction (S z₀) = compactRestriction (S (L (compactRestriction z₀)))
    rw [hLz]
  · rw [hd, hf, ← hd, hSz, hz₀]

namespace RationalFamily

/-- Descent along a chart-constant surjection preserves the denominator when the
numerator kills its kernel on a nonempty open set. -/
theorem exists_factorThrough
    (P : RationalFamily π₀ π₂ θ₀ θ₂)
    (D : ∀ t, InducedMap T B₀ π₀ (θ₀ t) π₁ (θ₁ t))
    (hD : ∀ t, Function.Surjective (D t))
    (d : CompactChart T B₀ π₀ →ₗ[ℂ] CompactChart T B₁ π₁)
    (hd : ∀ t f, compactRestriction (D t f) = d (compactRestriction f))
    {U : Set (ι → ℂ)} (hU : IsOpen U) (hne : U.Nonempty)
    (hker : ∀ t ∈ U, ∀ f, D t f = 0 → P.num t f = 0) :
    ∃ Q : RationalFamily π₁ π₂ θ₁ θ₂,
      Q.den = P.den ∧ ∀ t f, Q.num t (D t f) = P.num t f := by
  let := T.topology
  have hker' (t : ι → ℂ) (f : induced T B₀ π₀ (θ₀ t)) (hf : D t f = 0) :
      P.num t f = 0 := by
    apply compactRestriction_injective (θ₂ t)
    rw [P.chart, map_zero]
    apply (P.isEntireFamily_chartNumerator (compactRestriction f)).eq_zero_of_eqOn_open hU hne
    intro r hr
    let fr := extendParameter f (θ₀ r)
    have hfr := compactRestriction_extendParameter f (θ₀ r)
    have hDr : D r fr = 0 := by
      apply compactRestriction_injective (θ₁ r)
      rw [hd, hfr, ← hd, hf]
      simp only [map_zero]
    rw [← hfr, ← P.chart, hker r hr fr hDr, map_zero]
  let L (t : ι → ℂ) :
      induced T B₁ π₁ (θ₁ t) →ₗ[ℂ] induced T B₂ π₂ (θ₂ t) :=
    (D t).toLinearMap.liftOfSurjective (hD t)
      ⟨(P.num t).toLinearMap, fun f hf => hker' t f hf⟩
  have hL (t : ι → ℂ) (f : induced T B₀ π₀ (θ₀ t)) :
      L t (D t f) = P.num t f :=
    LinearMap.equivOfSurjective_apply _ _
  let num (t : ι → ℂ) : InducedMap T B₁ π₁ (θ₁ t) π₂ (θ₂ t) :=
    (L t).intertwiningMap_of_isIntertwiningMap _ _ fun g z => by
      obtain ⟨f, rfl⟩ := hD t z
      rw [← (D t).isIntertwining, hL, hL, (P.num t).isIntertwining]
  obtain ⟨ℓ, hℓ⟩ := exists_chartRightInverse D hD d hd
  refine ⟨{
    den := P.den
    den_ne_zero := P.den_ne_zero
    chartNumerator := fun χ => (P.chartNumerator χ).comp ℓ
    chartNumerator_polynomial := P.chartNumerator_polynomial.precomp ℓ
    num := num
    chart := ?_
  }, rfl, hL⟩
  intro t z
  obtain ⟨f, hf, hDf⟩ := hℓ t z
  change compactRestriction (L t z) = P.chartNumerator (parameterPoint T t) (ℓ (compactRestriction z))
  rw [← hDf, hL, P.chart, hf, hDf]

/-- A family with a parameter-independent map on the charts has a
presentation with denominator one. -/
def ofConstantChart
    (A : ∀ t, InducedMap T B₀ π₀ (θ₀ t) π₂ (θ₂ t))
    (a : CompactChart T B₀ π₀ →ₗ[ℂ] CompactChart T B₂ π₂)
    (ha : ∀ t f, compactRestriction (A t f) = a (compactRestriction f)) :
    RationalFamily π₀ π₂ θ₀ θ₂ where
  den := 1
  den_ne_zero := ⟨0, by simp [regularEval]⟩
  chartNumerator := fun _ => a
  chartNumerator_polynomial := by
    let := T.topology
    exact fun v => isPolynomialOn_const (a v)
  num := A
  chart := ha

@[simp] theorem denAt_ofConstantChart
    (A : ∀ t, InducedMap T B₀ π₀ (θ₀ t) π₂ (θ₂ t))
    (a : CompactChart T B₀ π₀ →ₗ[ℂ] CompactChart T B₂ π₂)
    (ha : ∀ t f, compactRestriction (A t f) = a (compactRestriction f)) (t : ι → ℂ) :
    (ofConstantChart A a ha).denAt t = 1 := by
  simp [denAt, ofConstantChart, regularEval]

private theorem isOpen_dense_regularLocus (P : RationalFamily π₀ π₂ θ₀ θ₂) :
    IsOpen {t | P.IsRegularAt t} ∧ Dense {t | P.IsRegularAt t} :=
  let entire := isEntire_regularEval T P.den
  ⟨entire.isOpen_ne_zero, entire.dense_ne_zero P.den_ne_zero⟩

section Composition

variable {B₃ : BlockShape N} {π₃ : Blocks.{uF, uV} T B₃} {θ₃ : (ι → ℂ) → Fin B₃.length → ℂ}
  (L : RationalFamily π₀ π₃ θ₀ θ₃) (R : RationalFamily π₃ π₂ θ₃ θ₂)
  (P : RationalFamily π₀ π₂ θ₀ θ₂)
  (D : ∀ t, InducedMap T B₀ π₀ (θ₀ t) π₁ (θ₁ t))
  (E : ∀ t, InducedMap T B₁ π₁ (θ₁ t) π₃ (θ₃ t))

private theorem cleared_of_factor {t : ι → ℂ} (ht : L.IsRegularAt t)
    (hL : L.value t = (E t).comp (D t))
    (hc : P.denAt t • (R.num t).comp (L.num t) = (L.denAt t * R.denAt t) • P.num t) :
    R.denAt t • P.num t = P.denAt t • ((R.num t).comp (E t)).comp (D t) := by
  rw [L.num_eq_smul_value ht, hL, Representation.IntertwiningMap.comp_smul,
    smul_comm (P.denAt t) (L.denAt t), ← smul_smul] at hc
  exact (smul_right_injective _ ht hc).symm

/-- In a cleared composition `P = R ∘ L`, suppose the values of `L` factor
as `E ∘ D` with constant chart maps and `D` surjective. A presentation
for `R ∘ E` then exists with the denominator of `P`. -/
theorem exists_factorThrough_composition
    (hD : ∀ t, Function.Surjective (D t))
    (d : CompactChart T B₀ π₀ →ₗ[ℂ] CompactChart T B₁ π₁)
    (hd : ∀ t f, compactRestriction (D t f) = d (compactRestriction f))
    (e : CompactChart T B₁ π₁ →ₗ[ℂ] CompactChart T B₃ π₃)
    (he : ∀ t f, compactRestriction (E t f) = e (compactRestriction f))
    (hL : ∀ t, L.IsRegularAt t → L.value t = (E t).comp (D t))
    (hc : ∀ t, P.denAt t • (R.num t).comp (L.num t) = (L.denAt t * R.denAt t) • P.num t) :
    ∃ Q : RationalFamily π₁ π₂ θ₁ θ₂, Q.den = P.den ∧
      ∀ t, R.denAt t • Q.num t = Q.denAt t • (R.num t).comp (E t) := by
  have hLocus := L.isOpen_dense_regularLocus
  have hU := isOpen_dense_inter hLocus R.isOpen_dense_regularLocus
  have hfac (t : ι → ℂ) (ht : L.IsRegularAt t) :=
    cleared_of_factor L R P D E ht (hL t ht) (hc t)
  have hker (t : ι → ℂ) (ht : L.IsRegularAt t ∧ R.IsRegularAt t)
      (f : induced T B₀ π₀ (θ₀ t)) (hf : D t f = 0) : P.num t f = 0 := by
    have h := congrArg (fun A => A f) (hfac t ht.1)
    simp only [Representation.IntertwiningMap.smul_apply, Representation.IntertwiningMap.comp_apply,
      hf, map_zero, smul_zero] at h
    exact (smul_eq_zero_iff_right ht.2).mp h
  obtain ⟨Q, hden, hnum⟩ := P.exists_factorThrough D hD d hd hU.1 hU.2.nonempty hker
  refine ⟨Q, hden, fun t => ?_⟩
  let C := ofConstantChart E e he
  have h (u : ι → ℂ) : Q.denAt u • (R.num u).comp (C.num u) =
      (C.denAt u * R.denAt u) • Q.num u := by
    apply cleared_comp_of_eqOn_open C R Q hLocus.1 hLocus.2.nonempty _ u
    intro r hr
    have hden' : Q.denAt r = P.denAt r := congrArg (fun b => regularEval T b r) hden
    rw [show C.denAt r = 1 from denAt_ofConstantChart E e he r, one_mul, hden']
    apply Representation.IntertwiningMap.ext
    apply LinearMap.ext
    intro f
    obtain ⟨g, rfl⟩ := hD r f
    change P.denAt r • R.num r (E r (D r g)) = R.denAt r • Q.num r (D r g)
    rw [hnum]
    exact (congrArg (fun A => A g) (hfac r hr)).symm
  have ht := (h t).symm
  rw [show C.denAt t = 1 from denAt_ofConstantChart E e he t, one_mul] at ht
  exact ht

/-- At any point of regularity of `P` and `Q`, a presentation `Q` of `R ∘ E`
has value satisfying `Q(t) ∘ D(t) = P(t)`. This specialization also works
at points where `R` is singular. -/
theorem value_comp_of_cleared_factor
    (d : CompactChart T B₀ π₀ →ₗ[ℂ] CompactChart T B₁ π₁)
    (hd : ∀ t f, compactRestriction (D t f) = d (compactRestriction f))
    (Q : RationalFamily π₁ π₂ θ₁ θ₂)
    (hL : ∀ t, L.IsRegularAt t → L.value t = (E t).comp (D t))
    (hc : ∀ t, P.denAt t • (R.num t).comp (L.num t) = (L.denAt t * R.denAt t) • P.num t)
    (hQ : ∀ t, R.denAt t • Q.num t = Q.denAt t • (R.num t).comp (E t))
    {t : ι → ℂ} (htP : P.IsRegularAt t) (htQ : Q.IsRegularAt t) :
    (Q.value t).comp (D t) = P.value t := by
  let C := ofConstantChart D d hd
  have hU := isOpen_dense_inter L.isOpen_dense_regularLocus R.isOpen_dense_regularLocus
  have h : P.denAt t • (Q.num t).comp (C.num t) = (C.denAt t * Q.denAt t) • P.num t := by
    apply cleared_comp_of_eqOn_open C Q P hU.1 hU.2.nonempty _ t
    rintro r ⟨hrL, hrR⟩
    have hfac := cleared_of_factor L R P D E hrL (hL r hrL) (hc r)
    rw [show C.denAt r = 1 from denAt_ofConstantChart D d hd r, one_mul]
    change P.denAt r • (Q.num r).comp (D r) = Q.denAt r • P.num r
    apply smul_right_injective _ hrR
    dsimp only
    have hq := congrArg (fun A => A.comp (D r)) (hQ r)
    simp only [Representation.IntertwiningMap.smul_comp] at hq
    rw [smul_comm (R.denAt r) (P.denAt r), hq, smul_comm (P.denAt r) (Q.denAt r),
      ← hfac, smul_comm (Q.denAt r) (R.denAt r)]
  have htC : C.IsRegularAt t := by
    change C.denAt t ≠ 0
    simp [C]
  have hCt : C.value t = D t := by
    change (C.denAt t)⁻¹ • D t = D t
    rw [show C.denAt t = 1 from denAt_ofConstantChart D d hd t, inv_one, one_smul]
  have hv := value_comp_of_cleared htC htQ htP h
  rw [hCt] at hv
  exact hv

end Composition

end RationalFamily

end Langlands.NormalizedIntertwining
