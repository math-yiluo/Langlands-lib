import Langlands.AlgebraicGeometry.AffineCechDeRhamSquareZeroChern

/-! # Comparing two corrected pullbacks of a first Chern cocycle -/

universe u

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry
open Langlands.AlgebraicGeometry.Picard
open Langlands.AlgebraicGeometry.Modules.CechResolution.AllSeq (inter)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1100000

namespace Langlands.AlgebraicGeometry.AffineCechDeRham.LocalPullbacks

open RelativeForms

variable {R : Type u} [CommRing R] {X Y : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of R)} {g : Y ⟶ Spec (CommRingCat.of R)}
  {U : Scheme.AffineOpenCover.{u} X} {V : Scheme.AffineOpenCover.{u} Y}
  {I : Ideal R} {β₁ β₂ : U.I₀ → V.I₀}
  (L₁ : LocalPullbacks (f := f) (g := g) (U := U) (V := V) I β₁)
  (L₂ : LocalPullbacks (f := f) (g := g) (U := U) (V := V) I β₂)
  {LY : LineBundle Y} (eY : CoverTrivialization V LY)
  (w : ∀ τ : Fin 1 → U.I₀, (tupleSections f U τ)ˣ)

lemma restrictSections_restrictSections {p q r : ℕ} (τ : Fin (r + 1) → U.I₀)
    (θ : Fin (q + 1) → Fin (r + 1)) (ψ : Fin (p + 1) → Fin (q + 1))
    (x : tupleSections f U ((τ ∘ θ) ∘ ψ)) :
    restrictSections f U τ θ (restrictSections f U (τ ∘ θ) ψ x) =
      restrictSections f U τ (θ ∘ ψ) x := by
  unfold restrictSections
  rw [← AlgHom.comp_apply]
  congr 1
  rw [← CommAlgCat.hom_comp, ← Functor.map_comp]
  rfl

/-- The chart unit of a vertex, restricted to the intersection of a tuple. -/
abbrev chartUnitAt {p : ℕ} (τ : Fin (p + 1) → U.I₀) (a : Fin (p + 1)) : (tupleSections f U τ)ˣ :=
  Units.map (restrictSections f U τ (vertex a)).toRingHom.toMonoidHom (w (τ ∘ vertex a))

lemma map_restrict_chartUnitAt {p q : ℕ} (τ : Fin (q + 1) → U.I₀)
    (θ : Fin (p + 1) → Fin (q + 1)) (a : Fin (p + 1)) :
    Units.map (restrictSections f U τ θ).toRingHom.toMonoidHom (chartUnitAt w (τ ∘ θ) a) =
      chartUnitAt w τ (θ a) := by
  apply Units.ext
  change restrictSections f U τ θ (restrictSections f U (τ ∘ θ) (vertex a)
    (w ((τ ∘ θ) ∘ vertex a)).val) = restrictSections f U τ (vertex (θ a)) (w (τ ∘ vertex (θ a))).val
  rw [restrictSections_restrictSections]
  rfl

private abbrev transitionAt {Z : Scheme.{u}} (k : Z ⟶ Spec (CommRingCat.of R))
    {W : Scheme.AffineOpenCover.{u} Z} {M : LineBundle Z} (e : CoverTrivialization W M)
    {p : ℕ} (τ : Fin (p + 1) → W.I₀) (a b : Fin (p + 1)) : (tupleSections k W τ)ˣ :=
  sectionUnit k (tupleTransition e e τ a b)

private lemma map_restrict_pulledTransition {β : U.I₀ → V.I₀}
    (L : LocalPullbacks (f := f) (g := g) (U := U) (V := V) I β) {p q : ℕ}
    (τ : Fin (q + 1) → U.I₀) (θ : Fin (p + 1) → Fin (q + 1)) (i a b : Fin (p + 1)) :
    Units.map (restrictSections f U τ θ).toRingHom.toMonoidHom (L.pulledTransition eY (τ ∘ θ) i a b) =
      L.pulledTransition eY τ (θ i) (θ a) (θ b) := by
  apply Units.ext
  change restrictSections f U τ θ (L.sections (τ ∘ θ) i
      (transitionAt g eY (β ∘ (τ ∘ θ)) a b).val) =
    L.sections τ (θ i) (transitionAt g eY (β ∘ τ) (θ a) (θ b)).val
  rw [L.restrictSections_apply]
  have hr : Units.map (restrictSections g V (β ∘ τ) θ).toRingHom.toMonoidHom
      (transitionAt g eY ((β ∘ τ) ∘ θ) a b) = transitionAt g eY (β ∘ τ) (θ a) (θ b) :=
    map_tupleTransition eY eY (β ∘ τ) θ a b
  exact congrArg (L.sections τ (θ i)) (congrArg (fun v : (tupleSections g V (β ∘ τ))ˣ => v.val) hr)

/-- The pulled-back transition of the first system, twisted by the chart units. -/
abbrev twistedTransition {p : ℕ} (τ : Fin (p + 1) → U.I₀) (i a b : Fin (p + 1)) :
    (tupleSections f U τ)ˣ :=
  (chartUnitAt w τ a)⁻¹ * L₁.pulledTransition eY τ i a b * chartUnitAt w τ b

lemma map_restrict_twistedTransition {p q : ℕ} (τ : Fin (q + 1) → U.I₀)
    (θ : Fin (p + 1) → Fin (q + 1)) (i a b : Fin (p + 1)) :
    Units.map (restrictSections f U τ θ).toRingHom.toMonoidHom (twistedTransition L₁ eY w (τ ∘ θ) i a b) =
      twistedTransition L₁ eY w τ (θ i) (θ a) (θ b) := by
  rw [twistedTransition, twistedTransition, map_mul, map_mul, map_inv, map_restrict_chartUnitAt,
    map_restrict_chartUnitAt, map_restrict_pulledTransition]

/-- The transitions pulled back by the second system agree modulo the extended ideal
with those pulled back by the first, twisted by chart units. -/
def CongruentPullbackPair : Prop :=
  ∀ τ : Fin 2 → U.I₀,
    (L₂.pulledTransition eY τ 0 0 1 : tupleSections f U τ) -
      (twistedTransition L₁ eY w τ 0 0 1 : tupleSections f U τ) ∈
        I.map (algebraMap R (tupleSections f U τ))

/-- Additive coordinate of the ratio of the second pulled transition and the twisted first one. -/
def pairRatioCochain : Cochains U (functions f) 1 :=
  fun τ => unitDelta (B := tupleSections f U τ)
    (L₂.pulledTransition eY τ 0 0 1 * (twistedTransition L₁ eY w τ 0 0 1)⁻¹)

/-- The logarithmic differentials of the chart units. -/
def chartDlogCochain : Cochains U (oneForms f) 0 :=
  fun τ => dlogSection f (w τ)

lemma restrict_pairRatioCochain {q : ℕ} (τ : Fin (q + 1) → U.I₀) (θ : Fin 2 → Fin (q + 1)) :
    restrictCochain (functions f) (pairRatioCochain L₁ L₂ eY w) τ θ =
      unitDelta (B := tupleSections f U τ) (L₂.pulledTransition eY τ (θ 0) (θ 0) (θ 1) *
        (twistedTransition L₁ eY w τ (θ 0) (θ 0) (θ 1))⁻¹) := by
  change restrictSections f U τ θ (unitDelta (L₂.pulledTransition eY (τ ∘ θ) 0 0 1 *
    (twistedTransition L₁ eY w (τ ∘ θ) 0 0 1)⁻¹)) = _
  rw [map_unitDelta, map_mul, map_inv, map_restrict_pulledTransition,
    map_restrict_twistedTransition]

lemma restrict_chartDlogCochain {q : ℕ} (τ : Fin (q + 1) → U.I₀) (a : Fin (q + 1)) :
    restrictCochain (oneForms f) (chartDlogCochain w) τ (vertex a) =
      dlog (R := R) (chartUnitAt w τ a) := by
  change (oneForms f).map _ (dlogSection f (w (τ ∘ vertex a))) = _
  rw [oneForms_map_dlogSection]
  rfl

lemma CongruentPullbackPair.restrict (h : CongruentPullbackPair L₁ L₂ eY w) {q : ℕ}
    (τ : Fin (q + 1) → U.I₀) (θ : Fin 2 → Fin (q + 1)) :
    (L₂.pulledTransition eY τ (θ 0) (θ 0) (θ 1) : tupleSections f U τ) -
      (twistedTransition L₁ eY w τ (θ 0) (θ 0) (θ 1) : tupleSections f U τ) ∈
        I.map (algebraMap R (tupleSections f U τ)) := by
  have hm := map_mem_extendedIdeal (restrictSections f U τ θ) (h (τ ∘ θ))
  rw [map_sub] at hm
  have hx := congrArg (fun v : (tupleSections f U τ)ˣ => v.val)
    (map_restrict_pulledTransition eY L₂ τ θ 0 0 1)
  have hy := congrArg (fun v : (tupleSections f U τ)ˣ => v.val)
    (map_restrict_twistedTransition L₁ eY w τ θ 0 0 1)
  change restrictSections f U τ θ (L₂.pulledTransition eY (τ ∘ θ) 0 0 1).val = _ at hx
  change restrictSections f U τ θ (twistedTransition L₁ eY w (τ ∘ θ) 0 0 1).val = _ at hy
  rw [hx, hy] at hm
  exact hm

private lemma conj_ratio {G : Type*} [CommGroup G] (a x y b : G) :
    (a⁻¹ * x * b) * (a⁻¹ * y * b)⁻¹ = x * y⁻¹ := by
  rw [mul_inv_rev, mul_inv_rev, inv_inv]
  calc a⁻¹ * x * b * (b⁻¹ * (y⁻¹ * a)) = (a⁻¹ * a) * (x * y⁻¹) * (b * b⁻¹) := by ac_rfl
    _ = x * y⁻¹ := by rw [inv_mul_cancel, mul_inv_cancel, one_mul, mul_one]

variable (hI : I * I = ⊥)

include hI in
private lemma cechD_pairRatioCochain (h : CongruentPullbackPair L₁ L₂ eY w) (τ : Fin 3 → U.I₀) :
    cechD U (functions f) 1 (pairRatioCochain L₁ L₂ eY w) τ =
      unitDelta (B := tupleSections f U τ)
          (L₂.pulledTransition eY τ 1 1 2 * (L₂.pulledTransition eY τ 0 1 2)⁻¹) -
        unitDelta (B := tupleSections f U τ)
          (L₁.pulledTransition eY τ 1 1 2 * (L₁.pulledTransition eY τ 0 1 2)⁻¹) := by
  have h₀ := h.restrict L₁ L₂ eY w τ (0 : Fin 3).succAbove
  have h₁ := h.restrict L₁ L₂ eY w τ (1 : Fin 3).succAbove
  have h₂ := h.restrict L₁ L₂ eY w τ (2 : Fin 3).succAbove
  change (L₂.pulledTransition eY τ 1 1 2 : tupleSections f U τ) -
    (twistedTransition L₁ eY w τ 1 1 2 : tupleSections f U τ) ∈ _ at h₀
  change (L₂.pulledTransition eY τ 0 0 2 : tupleSections f U τ) -
    (twistedTransition L₁ eY w τ 0 0 2 : tupleSections f U τ) ∈ _ at h₁
  change (L₂.pulledTransition eY τ 0 0 1 : tupleSections f U τ) -
    (twistedTransition L₁ eY w τ 0 0 1 : tupleSections f U τ) ∈ _ at h₂
  rw [cechD_one_apply, restrict_pairRatioCochain, restrict_pairRatioCochain,
    restrict_pairRatioCochain]
  change unitDelta (L₂.pulledTransition eY τ 1 1 2 * (twistedTransition L₁ eY w τ 1 1 2)⁻¹) -
      unitDelta (L₂.pulledTransition eY τ 0 0 2 * (twistedTransition L₁ eY w τ 0 0 2)⁻¹) +
      unitDelta (L₂.pulledTransition eY τ 0 0 1 * (twistedTransition L₁ eY w τ 0 0 1)⁻¹) = _
  -- the two cocycles at the first vertex
  have hX : L₂.pulledTransition eY τ 0 0 1 * L₂.pulledTransition eY τ 0 1 2 =
      L₂.pulledTransition eY τ 0 0 2 := by
    have ht : transitionAt g eY (β₂ ∘ τ) 0 1 * transitionAt g eY (β₂ ∘ τ) 1 2 =
        transitionAt g eY (β₂ ∘ τ) 0 2 := tupleTransition_mul eY eY eY (β₂ ∘ τ) 0 1 2
    rw [pulledTransition, pulledTransition, pulledTransition, ← map_mul]
    exact congrArg _ ht
  have hP : L₁.pulledTransition eY τ 0 0 1 * L₁.pulledTransition eY τ 0 1 2 =
      L₁.pulledTransition eY τ 0 0 2 := by
    have ht : transitionAt g eY (β₁ ∘ τ) 0 1 * transitionAt g eY (β₁ ∘ τ) 1 2 =
        transitionAt g eY (β₁ ∘ τ) 0 2 := tupleTransition_mul eY eY eY (β₁ ∘ τ) 0 1 2
    rw [pulledTransition, pulledTransition, pulledTransition, ← map_mul]
    exact congrArg _ ht
  have hY : twistedTransition L₁ eY w τ 0 0 1 * twistedTransition L₁ eY w τ 0 1 2 =
      twistedTransition L₁ eY w τ 0 0 2 := by
    rw [twistedTransition, twistedTransition, twistedTransition, ← hP]
    group
  have hL₂ : (L₂.pulledTransition eY τ 0 1 2 : tupleSections f U τ) -
      (L₂.pulledTransition eY τ 1 1 2 : tupleSections f U τ) ∈
        I.map (algebraMap R (tupleSections f U τ)) :=
    L₂.congruent τ 0 1 (transitionAt g eY (β₂ ∘ τ) 1 2).val
  have hL₁ : (L₁.pulledTransition eY τ 1 1 2 : tupleSections f U τ) -
      (L₁.pulledTransition eY τ 0 1 2 : tupleSections f U τ) ∈
        I.map (algebraMap R (tupleSections f U τ)) :=
    L₁.congruent τ 1 0 (transitionAt g eY (β₁ ∘ τ) 1 2).val
  have h₁₂ : (L₂.pulledTransition eY τ 0 1 2 : tupleSections f U τ) -
      (twistedTransition L₁ eY w τ 1 1 2 : tupleSections f U τ) ∈
        I.map (algebraMap R (tupleSections f U τ)) := by
    have := Ideal.add_mem _ hL₂ h₀
    rwa [sub_add_sub_cancel] at this
  have h₁₂' : (twistedTransition L₁ eY w τ 1 1 2 : tupleSections f U τ) -
      (twistedTransition L₁ eY w τ 0 1 2 : tupleSections f U τ) ∈
        I.map (algebraMap R (tupleSections f U τ)) := by
    have hm := Ideal.mul_mem_left _ ((chartUnitAt w τ 1)⁻¹ * chartUnitAt w τ 2 :
      (tupleSections f U τ)ˣ).val hL₁
    convert hm using 1
    simp only [twistedTransition, Units.val_mul]
    ring
  have hc := unitDelta_cocycle (B := tupleSections f U τ) hI
    (L₂.pulledTransition eY τ 0 0 1) (L₂.pulledTransition eY τ 0 1 2)
    (L₂.pulledTransition eY τ 0 0 2) (twistedTransition L₁ eY w τ 0 0 1)
    (twistedTransition L₁ eY w τ 0 1 2) (twistedTransition L₁ eY w τ 0 0 2)
    (twistedTransition L₁ eY w τ 1 1 2) hX hY h₂ h₁₂ h₁ h₁₂'
  have hsplit : unitDelta (L₂.pulledTransition eY τ 1 1 2 * (twistedTransition L₁ eY w τ 1 1 2)⁻¹) =
      unitDelta (L₂.pulledTransition eY τ 1 1 2 * (L₂.pulledTransition eY τ 0 1 2)⁻¹) +
        unitDelta (L₂.pulledTransition eY τ 0 1 2 * (twistedTransition L₁ eY w τ 1 1 2)⁻¹) := by
    have hn : (L₂.pulledTransition eY τ 1 1 2 : tupleSections f U τ) -
        (L₂.pulledTransition eY τ 0 1 2 : tupleSections f U τ) ∈
          I.map (algebraMap R (tupleSections f U τ)) := by
      rw [← neg_sub]
      exact Submodule.neg_mem _ hL₂
    rw [← unitDelta_mul hI _ _ (unitDelta_ratio_mem _ _ hn) (unitDelta_ratio_mem _ _ h₁₂)]
    congr 1
    group
  have hratio : twistedTransition L₁ eY w τ 1 1 2 * (twistedTransition L₁ eY w τ 0 1 2)⁻¹ =
      L₁.pulledTransition eY τ 1 1 2 * (L₁.pulledTransition eY τ 0 1 2)⁻¹ := by
    exact conj_ratio _ _ _ _
  rw [hsplit]
  rw [hratio] at hc
  linear_combination hc

private lemma restrict_firstChern_edge {β : U.I₀ → V.I₀} (τ : Fin 3 → U.I₀) :
    restrictCochain (oneForms g) (firstChernCocycle g V LY eY).2.1 (β ∘ τ) (0 : Fin 3).succAbove =
      dlogSection g (tupleTransition eY eY (β ∘ τ) 1 2) := by
  rw [restrictCochain, firstChernCocycle_snd_fst, oneForms_map_dlogSection, transitionUnit,
    map_tupleTransition]
  rfl

private lemma restrict_twoForms_zero {β : U.I₀ → V.I₀} (τ : Fin 2 → U.I₀) :
    restrictCochain (twoForms g) (0 : Cochains V (twoForms g) 0) (β ∘ τ) (vertex 1) = 0 := by
  change mapTwo (restrictSections g V (β ∘ τ) (vertex 1)) 0 = 0
  exact map_zero _

include hI in
/-- The corrected pullbacks of a first Chern cocycle along two local pullback systems
whose pulled-back transitions agree modulo the extended ideal up to chart units differ by
a total boundary, with the explicit primitive of the ratio cochain and the logarithmic
differentials of the chart units. -/
theorem cochainTwo_firstChern_sub_of_congruentPair (h : CongruentPullbackPair L₁ L₂ eY w) :
    L₁.cochainTwo hI (firstChernCocycle g V LY eY) - L₂.cochainTwo hI (firstChernCocycle g V LY eY) =
      D1 f U (pairRatioCochain L₁ L₂ eY w, -chartDlogCochain w) := by
  refine Prod.ext (funext fun τ => ?_) (Prod.ext (funext fun τ => ?_) (funext fun τ => ?_))
  · change (L₁.cochainTwo hI (firstChernCocycle g V LY eY)).1 τ -
        (L₂.cochainTwo hI (firstChernCocycle g V LY eY)).1 τ =
      cechD U (functions f) 1 (pairRatioCochain L₁ L₂ eY w) τ
    rw [cochainTwo_fst, cochainTwo_fst, cechD_pairRatioCochain L₁ L₂ eY w hI h,
      restrict_firstChern_edge, restrict_firstChern_edge]
    change (L₁.sections τ 0 0 - L₁.contraction hI τ 1 0
        (dlog (R := R) (transitionAt g eY (β₁ ∘ τ) 1 2))) -
      (L₂.sections τ 0 0 - L₂.contraction hI τ 1 0
        (dlog (R := R) (transitionAt g eY (β₂ ∘ τ) 1 2))) = _
    rw [map_zero, map_zero, zero_sub, zero_sub, contractDifferenceOne_dlog,
      contractDifferenceOne_dlog]
    change -unitDelta (L₁.pulledTransition eY τ 1 1 2 * (L₁.pulledTransition eY τ 0 1 2)⁻¹) -
      -unitDelta (L₂.pulledTransition eY τ 1 1 2 * (L₂.pulledTransition eY τ 0 1 2)⁻¹) = _
    ring
  · change (L₁.cochainTwo hI (firstChernCocycle g V LY eY)).2.1 τ -
        (L₂.cochainTwo hI (firstChernCocycle g V LY eY)).2.1 τ =
      cechD U (oneForms f) 0 (-chartDlogCochain w) τ -
        cochainMap U (exteriorD0 f) 1 (pairRatioCochain L₁ L₂ eY w) τ
    rw [cochainTwo_snd_fst, cochainTwo_snd_fst]
    change mapOne (L₁.sections τ 0) (dlog (R := R) (transitionAt g eY (β₁ ∘ τ) 0 1)) +
        contractDifferenceTwo (L₁.sections τ 1) (L₁.sections τ 0) hI (L₁.congruent τ 1 0)
          (restrictCochain (twoForms g) (0 : Cochains V (twoForms g) 0) (β₁ ∘ τ) (vertex 1)) -
      (mapOne (L₂.sections τ 0) (dlog (R := R) (transitionAt g eY (β₂ ∘ τ) 0 1)) +
        contractDifferenceTwo (L₂.sections τ 1) (L₂.sections τ 0) hI (L₂.congruent τ 1 0)
          (restrictCochain (twoForms g) (0 : Cochains V (twoForms g) 0) (β₂ ∘ τ) (vertex 1))) = _
    rw [restrict_twoForms_zero, restrict_twoForms_zero, map_zero, map_zero, add_zero, add_zero,
      map_neg, Pi.neg_apply, cechD_zero_apply, restrict_chartDlogCochain,
      restrict_chartDlogCochain]
    change mapOne (L₁.sections τ 0) (dlog (R := R) (transitionAt g eY (β₁ ∘ τ) 0 1)) -
      mapOne (L₂.sections τ 0) (dlog (R := R) (transitionAt g eY (β₂ ∘ τ) 0 1)) =
      -(dlog (R := R) (chartUnitAt w τ 1) - dlog (R := R) (chartUnitAt w τ 0)) -
        dZero R (tupleSections f U τ) (unitDelta (L₂.pulledTransition eY τ 0 0 1 *
          (twistedTransition L₁ eY w τ 0 0 1)⁻¹))
    rw [mapOne_dlog, mapOne_dlog, ← dlog_sub_eq_d_unitDelta hI _ _ (h τ), twistedTransition,
      dlog_mul, dlog_mul, dlog_inv]
    change dlog (R := R) (L₁.pulledTransition eY τ 0 0 1) - dlog (R := R) (L₂.pulledTransition eY τ 0 0 1) = _
    abel
  · change mapTwo (L₁.sections τ 0) 0 - mapTwo (L₂.sections τ 0) 0 =
      dOne R (tupleSections f U τ) (-dlogSection f (w τ))
    rw [map_zero, map_zero, sub_zero, map_neg, dlogSection]
    rw [dOne_dlog, neg_zero]

include hI in
/-- Under the same hypothesis the two corrected pullbacks agree on the class of the
first Chern cocycle in degree-two total cochains modulo total boundaries. -/
theorem degreeTwoQuotientPullback_firstChern_eq_of_congruentPair
    (h : CongruentPullbackPair L₁ L₂ eY w) :
    L₁.degreeTwoQuotientPullback hI ((D1 g V).range.mkQ (firstChernCocycle g V LY eY)) =
      L₂.degreeTwoQuotientPullback hI ((D1 g V).range.mkQ (firstChernCocycle g V LY eY)) := by
  rw [degreeTwoQuotientPullback_class, degreeTwoQuotientPullback_class, ← sub_eq_zero, ← map_sub,
    cochainTwo_firstChern_sub_of_congruentPair L₁ L₂ eY w hI h, Submodule.mkQ_apply,
    Submodule.Quotient.mk_eq_zero]
  exact LinearMap.mem_range_self _ _

end Langlands.AlgebraicGeometry.AffineCechDeRham.LocalPullbacks
