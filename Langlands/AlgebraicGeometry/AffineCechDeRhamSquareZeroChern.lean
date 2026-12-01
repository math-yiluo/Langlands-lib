import Langlands.AlgebraicGeometry.AffineCechDeRhamSquareZeroDegreeTwo
import Langlands.AlgebraicGeometry.AffineCechDeRhamSquareZeroDlog

/-! # Corrected pullback of the first Chern cocycle -/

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
  {I : Ideal R} {β : U.I₀ → V.I₀} (L : LocalPullbacks (f := f) (g := g) (U := U) (V := V) I β)
  {LX : LineBundle X} {LY : LineBundle Y} (eX : CoverTrivialization U LX)
  (eY : CoverTrivialization V LY)

private abbrev algebraTransition {Z : Scheme.{u}} (k : Z ⟶ Spec (CommRingCat.of R))
    {W : Scheme.AffineOpenCover.{u} Z} {M : LineBundle Z} (e : CoverTrivialization W M)
    {p : ℕ} (τ : Fin (p + 1) → W.I₀) (a b : Fin (p + 1)) : (tupleSections k W τ)ˣ :=
  sectionUnit k (tupleTransition e e τ a b)

/-- The target transition unit pulled back by the lift at vertex `i` of the source tuple. -/
abbrev pulledTransition {p : ℕ} (τ : Fin (p + 1) → U.I₀) (i a b : Fin (p + 1)) :
    (tupleSections f U τ)ˣ :=
  Units.map (L.sections τ i).toRingHom.toMonoidHom (algebraTransition g eY (β ∘ τ) a b)

/-- The source transition unit and the pulled-back target transition unit agree modulo the
extended ideal on every pair intersection. -/
def CongruentTransitions : Prop :=
  ∀ τ : Fin 2 → U.I₀,
    (algebraTransition f eX τ 0 1 : tupleSections f U τ) - (L.pulledTransition eY τ 0 0 1 : tupleSections f U τ) ∈
      I.map (algebraMap R (tupleSections f U τ))

/-- Additive coordinate of the ratio between the source transition and the transition
pulled back by the lift at the first vertex. -/
def transitionRatioCochain : Cochains U (functions f) 1 :=
  fun τ => unitDelta (B := tupleSections f U τ)
    (algebraTransition f eX τ 0 1 * (L.pulledTransition eY τ 0 0 1)⁻¹)

private lemma map_restrictSections_transition {p q : ℕ} (τ : Fin (q + 1) → U.I₀)
    (θ : Fin (p + 1) → Fin (q + 1)) (a b : Fin (p + 1)) :
    Units.map (restrictSections f U τ θ).toRingHom.toMonoidHom (algebraTransition f eX (τ ∘ θ) a b) =
      algebraTransition f eX τ (θ a) (θ b) :=
  map_tupleTransition eX eX τ θ a b

private lemma map_restrictSections_pulledTransition {p q : ℕ} (τ : Fin (q + 1) → U.I₀)
    (θ : Fin (p + 1) → Fin (q + 1)) (i a b : Fin (p + 1)) :
    Units.map (restrictSections f U τ θ).toRingHom.toMonoidHom (L.pulledTransition eY (τ ∘ θ) i a b) =
      L.pulledTransition eY τ (θ i) (θ a) (θ b) := by
  apply Units.ext
  change restrictSections f U τ θ (L.sections (τ ∘ θ) i
      (algebraTransition g eY (β ∘ (τ ∘ θ)) a b).val) =
    L.sections τ (θ i) (algebraTransition g eY (β ∘ τ) (θ a) (θ b)).val
  rw [L.restrictSections_apply]
  have hr := map_restrictSections_transition (f := g) eY (β ∘ τ) θ a b
  exact congrArg (L.sections τ (θ i)) (congrArg
    (fun v : (tupleSections g V (β ∘ τ))ˣ => v.val) hr)

private lemma restrict_transitionRatioCochain {q : ℕ} (τ : Fin (q + 1) → U.I₀)
    (θ : Fin 2 → Fin (q + 1)) :
    restrictCochain (functions f) (L.transitionRatioCochain eX eY) τ θ =
      unitDelta (B := tupleSections f U τ) (algebraTransition f eX τ (θ 0) (θ 1) * (L.pulledTransition eY τ (θ 0) (θ 0) (θ 1))⁻¹) := by
  change restrictSections f U τ θ (unitDelta
    (algebraTransition f eX (τ ∘ θ) 0 1 * (L.pulledTransition eY (τ ∘ θ) 0 0 1)⁻¹)) = _
  rw [map_unitDelta, map_mul, map_inv, map_restrictSections_transition, map_restrictSections_pulledTransition]

private lemma CongruentTransitions.restrict (h : L.CongruentTransitions eX eY)
    {q : ℕ} (τ : Fin (q + 1) → U.I₀) (θ : Fin 2 → Fin (q + 1)) :
    (algebraTransition f eX τ (θ 0) (θ 1) : tupleSections f U τ) -
      (L.pulledTransition eY τ (θ 0) (θ 0) (θ 1) : tupleSections f U τ) ∈
        I.map (algebraMap R (tupleSections f U τ)) := by
  have hm := map_mem_extendedIdeal (restrictSections f U τ θ) (h (τ ∘ θ))
  rw [map_sub] at hm
  change (_ : tupleSections f U τ) - _ ∈ _ at hm
  have hx := congrArg (fun v : (tupleSections f U τ)ˣ => v.val)
    (map_restrictSections_transition eX τ θ 0 1)
  have hy := congrArg (fun v : (tupleSections f U τ)ˣ => v.val)
    (L.map_restrictSections_pulledTransition eY τ θ 0 0 1)
  change restrictSections f U τ θ (algebraTransition f eX (τ ∘ θ) 0 1).val = _ at hx
  change restrictSections f U τ θ (L.pulledTransition eY (τ ∘ θ) 0 0 1).val = _ at hy
  rw [hx, hy] at hm
  exact hm

variable (hI : I * I = ⊥)

include hI in
private lemma cechD_transitionRatioCochain (h : L.CongruentTransitions eX eY) (τ : Fin 3 → U.I₀) :
    cechD U (functions f) 1 (L.transitionRatioCochain eX eY) τ =
      -unitDelta (B := tupleSections f U τ) (L.pulledTransition eY τ 1 1 2 * (L.pulledTransition eY τ 0 1 2)⁻¹) := by
  have h₀ := CongruentTransitions.restrict L eX eY h τ (0 : Fin 3).succAbove
  have h₁ := CongruentTransitions.restrict L eX eY h τ (1 : Fin 3).succAbove
  have h₂ := CongruentTransitions.restrict L eX eY h τ (2 : Fin 3).succAbove
  have hY : L.pulledTransition eY τ 0 0 1 * L.pulledTransition eY τ 0 1 2 =
      L.pulledTransition eY τ 0 0 2 := by
    have htuple : algebraTransition g eY (β ∘ τ) 0 1 * algebraTransition g eY (β ∘ τ) 1 2 =
        algebraTransition g eY (β ∘ τ) 0 2 := tupleTransition_mul eY eY eY (β ∘ τ) 0 1 2
    rw [pulledTransition, pulledTransition, pulledTransition, ← map_mul, htuple]
  rw [cechD_one_apply, restrict_transitionRatioCochain, restrict_transitionRatioCochain,
    restrict_transitionRatioCochain]
  exact unitDelta_cocycle (B := tupleSections f U τ) hI _ _ _ _ _ _ _ (tupleTransition_mul eX eX eX τ 0 1 2) hY
    h₂ h₀ h₁ (L.congruent τ 1 0 (algebraTransition g eY (β ∘ τ) 1 2).val)

/-- With congruent transition units on the reduction, the difference of the first Chern
cocycle and its corrected pullback is the boundary of the negative additive ratio cochain. -/
theorem firstChernCocycle_sub_cochainTwo (h : L.CongruentTransitions eX eY) :
    firstChernCocycle f U LX eX - L.cochainTwo hI (firstChernCocycle g V LY eY) =
      D1 f U (-L.transitionRatioCochain eX eY, 0) := by
  refine Prod.ext (funext fun τ => ?_) (Prod.ext (funext fun τ => ?_) (funext fun τ => ?_))
  · change (0 : (functions f).obj (op (inter (coverOpens U) τ))) - (L.cochainTwo hI (firstChernCocycle g V LY eY)).1 τ =
      cechD U (functions f) 1 (-L.transitionRatioCochain eX eY) τ
    rw [cochainTwo_fst, map_neg, Pi.neg_apply, L.cechD_transitionRatioCochain eX eY hI h]
    have hr : restrictCochain (oneForms g) (firstChernCocycle g V LY eY).2.1 (β ∘ τ) (0 : Fin 3).succAbove =
        dlogSection g (tupleTransition eY eY (β ∘ τ) 1 2) := by
      rw [restrictCochain, firstChernCocycle_snd_fst, oneForms_map_dlogSection, transitionUnit,
        map_tupleTransition]
      rfl
    rw [hr]
    change 0 - (L.sections τ 0 0 - L.contraction hI τ 1 0
      (dlog (R := R) (algebraTransition g eY (β ∘ τ) 1 2))) = _
    rw [map_zero, zero_sub, zero_sub, neg_neg, neg_neg]
    exact contractDifferenceOne_dlog _ _ hI _ _
  · change dlogSection f (transitionUnit eX τ) -
      (L.cochainTwo hI (firstChernCocycle g V LY eY)).2.1 τ =
        cechD U (oneForms f) 0 0 τ -
          cochainMap U (exteriorD0 f) 1 (-L.transitionRatioCochain eX eY) τ
    rw [cochainTwo_snd_fst, map_zero, Pi.zero_apply, map_neg, Pi.neg_apply, zero_sub, neg_neg]
    change dlog (R := R) (algebraTransition f eX τ 0 1) -
      (mapOne (L.sections τ 0) (dlog (R := R) (algebraTransition g eY (β ∘ τ) 0 1)) +
        contractDifferenceTwo (L.sections τ 1) (L.sections τ 0) hI (L.congruent τ 1 0)
          (restrictCochain (twoForms g) 0 (β ∘ τ) (vertex 1))) = _
    have hr : restrictCochain (twoForms g) 0 (β ∘ τ) (vertex 1) = 0 := by
      change mapTwo (restrictSections g V (β ∘ τ) (vertex 1)) 0 = 0
      exact map_zero _
    rw [hr, map_zero, add_zero, mapOne_dlog]
    exact dlog_sub_eq_d_unitDelta hI _ _ (h τ)
  · change (0 : Two R (tupleSections f U τ)) -
      mapTwo (L.sections τ 0) 0 = dOne R (tupleSections f U τ) 0
    rw [map_zero, sub_zero, map_zero]

/-- Corrected pullback carries the class of the target first Chern cocycle to the class
of the source first Chern cocycle when their transition units agree on the reduction. -/
theorem degreeTwoQuotientPullback_firstChern (h : L.CongruentTransitions eX eY) :
    L.degreeTwoQuotientPullback hI ((D1 g V).range.mkQ (firstChernCocycle g V LY eY)) =
      (D1 f U).range.mkQ (firstChernCocycle f U LX eX) := by
  symm
  rw [degreeTwoQuotientPullback_class, ← sub_eq_zero, ← map_sub, firstChernCocycle_sub_cochainTwo L eX eY hI h,
    Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact LinearMap.mem_range_self _ _

end Langlands.AlgebraicGeometry.AffineCechDeRham.LocalPullbacks
