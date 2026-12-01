import Langlands.AlgebraicGeometry.AffineCechDeRhamCupOne
import Langlands.AlgebraicGeometry.AffineCechDeRhamSquareZeroCupAlgebra
import Langlands.AlgebraicGeometry.AffineCechDeRhamSquareZeroDegreeTwo

/-! # Compatibility of the cup product with corrected pullback -/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1900000

namespace Langlands.AlgebraicGeometry.AffineCechDeRham.LocalPullbacks

open RelativeForms

variable {R : Type u} [CommRing R] {X Y : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of R)} {g : Y ⟶ Spec (CommRingCat.of R)}
  {U : Scheme.AffineOpenCover.{u} X} {V : Scheme.AffineOpenCover.{u} Y}
  {I : Ideal R} {β : U.I₀ → V.I₀} (L : LocalPullbacks (f := f) (g := g) (U := U) (V := V) I β)
  (hI : I * I = ⊥)

private def cupCorrection (a b : C1 g V) : C1 f U :=
  (fun τ => -(L.sections τ 0 (a.1 (β ∘ τ)) *
    L.contraction hI τ 1 0 (restrictCochain (oneForms g) b.2 (β ∘ τ) (vertex 1))), 0)

private lemma cupCorrection_functions (a b : cocycles g V) (τ : Fin 3 → U.I₀) :
    (cupOneCochain f U (L.cochainOne hI a.val) (L.cochainOne hI b.val)).1 τ -
      (L.cochainTwo hI (cupOneCochain g V a.val b.val)).1 τ =
        (D1 f U (L.cupCorrection hI a.val b.val)).1 τ := by
  let σ := β ∘ τ
  let θ₀ := (0 : Fin 3).succAbove
  let θ₁ := (1 : Fin 3).succAbove
  let θ₂ := (2 : Fin 3).succAbove
  let r₀ := restrictSections g V σ θ₀
  let r₁ := restrictSections g V σ θ₁
  let r₂ := restrictSections g V σ θ₂
  let x₁₂ : tupleSections g V (σ ∘ θ₀) := a.val.1 (σ ∘ θ₀)
  let x₀₂ : tupleSections g V (σ ∘ θ₁) := a.val.1 (σ ∘ θ₁)
  let x₀₁ : tupleSections g V (σ ∘ θ₂) := a.val.1 (σ ∘ θ₂)
  let y₁₂ : tupleSections g V (σ ∘ θ₀) := b.val.1 (σ ∘ θ₀)
  let a₁ : Ω[(tupleSections g V σ)⁄R] := restrictCochain (oneForms g) a.val.2 σ (vertex 1)
  let b₁ : Ω[(tupleSections g V σ)⁄R] := restrictCochain (oneForms g) b.val.2 σ (vertex 1)
  let b₂ : Ω[(tupleSections g V σ)⁄R] := restrictCochain (oneForms g) b.val.2 σ (vertex 2)
  have hx : r₀ x₁₂ - r₁ x₀₂ + r₂ x₀₁ = 0 := by
    have hh := congrFun (cocycle_conditions a).1 σ
    rwa [cechD_one_apply] at hh
  have hy : b₂ - b₁ = dZero R _ (r₀ y₁₂) := by
    have hb := congrFun (cocycle_conditions b).2.1 (σ ∘ θ₀)
    rw [cechD_zero_apply, cochainMap_apply] at hb
    let b₂' : Ω[(tupleSections g V (σ ∘ θ₀))⁄R] :=
      restrictCochain (oneForms g) b.val.2 (σ ∘ θ₀) (vertex 1)
    let b₁' : Ω[(tupleSections g V (σ ∘ θ₀))⁄R] :=
      restrictCochain (oneForms g) b.val.2 (σ ∘ θ₀) (vertex 0)
    change b₂' - b₁' = dZero R _ y₁₂ at hb
    have h := congrArg (mapOne r₀) hb
    rw [map_sub] at h
    have h₁ : mapOne r₀ b₁' = b₁ := restrictOne_vertex b.val.2 σ θ₀ 0
    have h₂ : mapOne r₀ b₂' = b₂ := restrictOne_vertex b.val.2 σ θ₀ 1
    rw [h₁, h₂] at h
    exact h.trans (mapOne_d r₀ y₁₂)
  have hm : restrictCochain (oneForms g) (cupOneCochain g V a.val b.val).2.1 σ θ₀ =
      (r₀ x₁₂) • b₂ - (r₀ y₁₂) • a₁ := by
    let b₂' : Ω[(tupleSections g V (σ ∘ θ₀))⁄R] :=
      restrictCochain (oneForms g) b.val.2 (σ ∘ θ₀) (vertex 1)
    let a₁' : Ω[(tupleSections g V (σ ∘ θ₀))⁄R] :=
      restrictCochain (oneForms g) a.val.2 (σ ∘ θ₀) (vertex 0)
    change mapOne r₀ (x₁₂ • b₂' - y₁₂ • a₁') = _
    rw [map_sub, (mapOne r₀).map_smulₛₗ, (mapOne r₀).map_smulₛₗ]
    have h₁ : mapOne r₀ a₁' = a₁ := restrictOne_vertex a.val.2 σ θ₀ 0
    have h₂ : mapOne r₀ b₂' = b₂ := restrictOne_vertex b.val.2 σ θ₀ 1
    rw [h₁, h₂]
    rfl
  change restrictSections f U τ θ₂ ((L.cochainOne hI a.val).1 (τ ∘ θ₂)) *
      restrictSections f U τ θ₀ ((L.cochainOne hI b.val).1 (τ ∘ θ₀)) -
        (show tupleSections f U τ from (L.cochainTwo hI (cupOneCochain g V a.val b.val)).1 τ) =
      cechD U (functions f) 1 (L.cupCorrection hI a.val b.val).1 τ
  rw [cochainTwo_fst, hm, cechD_one_apply]
  simp only [cochainOne_fst, map_add, L.restrictSections_apply, L.restrictSections_contraction]
  change (L.sections τ 0 (r₂ x₀₁) +
      L.contraction hI τ 1 0 (mapOne r₂ (restrictCochain (oneForms g) a.val.2 (σ ∘ θ₂) (vertex 1)))) *
    (L.sections τ 1 (r₀ y₁₂) +
      L.contraction hI τ 2 1 (mapOne r₀ (restrictCochain (oneForms g) b.val.2 (σ ∘ θ₀) (vertex 1)))) -
    (L.sections τ 0 (r₂ x₀₁ * r₀ y₁₂) - L.contraction hI τ 1 0 ((r₀ x₁₂) • b₂ - (r₀ y₁₂) • a₁)) =
    restrictSections f U τ θ₀ (-(L.sections (τ ∘ θ₀) 0 x₁₂ *
      L.contraction hI (τ ∘ θ₀) 1 0 (restrictCochain (oneForms g) b.val.2 (σ ∘ θ₀) (vertex 1)))) -
    restrictSections f U τ θ₁ (-(L.sections (τ ∘ θ₁) 0 x₀₂ *
      L.contraction hI (τ ∘ θ₁) 1 0 (restrictCochain (oneForms g) b.val.2 (σ ∘ θ₁) (vertex 1)))) +
    restrictSections f U τ θ₂ (-(L.sections (τ ∘ θ₂) 0 x₀₁ *
      L.contraction hI (τ ∘ θ₂) 1 0 (restrictCochain (oneForms g) b.val.2 (σ ∘ θ₂) (vertex 1))))
  simp only [map_neg, map_mul, L.restrictSections_apply, L.restrictSections_contraction]
  have hA₁ : mapOne r₂ (restrictCochain (oneForms g) a.val.2 (σ ∘ θ₂) (vertex 1)) = a₁ :=
    restrictOne_vertex a.val.2 σ θ₂ 1
  have hB₁ : mapOne r₂ (restrictCochain (oneForms g) b.val.2 (σ ∘ θ₂) (vertex 1)) = b₁ :=
    restrictOne_vertex b.val.2 σ θ₂ 1
  have hB₂ : mapOne r₁ (restrictCochain (oneForms g) b.val.2 (σ ∘ θ₁) (vertex 1)) = b₂ :=
    restrictOne_vertex b.val.2 σ θ₁ 1
  have hB₃ : mapOne r₀ (restrictCochain (oneForms g) b.val.2 (σ ∘ θ₀) (vertex 1)) = b₂ :=
    restrictOne_vertex b.val.2 σ θ₀ 1
  rw [hA₁, hB₁, hB₂, hB₃]
  have e₀₀ : θ₀ 0 = 1 := by decide
  have e₀₁ : θ₀ 1 = 2 := by decide
  have e₁₀ : θ₁ 0 = 0 := by decide
  have e₁₁ : θ₁ 1 = 2 := by decide
  have e₂₀ : θ₂ 0 = 0 := by decide
  have e₂₁ : θ₂ 1 = 1 := by decide
  rw [e₀₀, e₀₁, e₁₀, e₁₁, e₂₀, e₂₁]
  simpa only [map_mul] using squareZeroCup_function hI (L.sections τ 0) (L.sections τ 1) (L.congruent τ 1 0)
    (L.sections τ 2) (L.congruent τ 2 1) (L.congruent τ 2 0)
    (r₂ x₀₁) (r₁ x₀₂) (r₀ x₁₂) (r₀ y₁₂) a₁ b₁ b₂ hx hy

private lemma cupCorrection_oneForms (a b : cocycles g V) (τ : Fin 2 → U.I₀) :
    (cupOneCochain f U (L.cochainOne hI a.val) (L.cochainOne hI b.val)).2.1 τ -
      (L.cochainTwo hI (cupOneCochain g V a.val b.val)).2.1 τ =
        (D1 f U (L.cupCorrection hI a.val b.val)).2.1 τ := by
  let σ := β ∘ τ
  let x : tupleSections g V σ := a.val.1 σ
  let y : tupleSections g V σ := b.val.1 σ
  let a₀ : Ω[(tupleSections g V σ)⁄R] := restrictCochain (oneForms g) a.val.2 σ (vertex 0)
  let a₁ : Ω[(tupleSections g V σ)⁄R] := restrictCochain (oneForms g) a.val.2 σ (vertex 1)
  let b₁ : Ω[(tupleSections g V σ)⁄R] := restrictCochain (oneForms g) b.val.2 σ (vertex 1)
  have hx : a₁ - a₀ = dZero R _ x := by
    have h := congrFun (cocycle_conditions a).2.1 σ
    rwa [cechD_zero_apply] at h
  have closed (v : cocycles g V) : dOne R _ (restrictCochain (oneForms g) v.val.2 σ (vertex 1)) = 0 := by
    let s := restrictSections g V σ (vertex 1)
    change dOne R _ (mapOne s (v.val.2 (σ ∘ vertex 1))) = 0
    rw [dOne_natural, show dOne R _ (v.val.2 (σ ∘ vertex 1)) = 0 from
      congrFun (cocycle_conditions v).2.2 _, map_zero]
  have hw : restrictCochain (twoForms g) (cupOneCochain g V a.val b.val).2.2 σ (vertex 1) = wedge a₁ b₁ :=
    mapTwo_wedge (restrictSections g V σ (vertex 1)) _ _
  have hD : (D1 f U (L.cupCorrection hI a.val b.val)).2.1 τ =
      dZero R _ (L.sections τ 0 x * L.contraction hI τ 1 0 b₁) := by
    change (cechD U (oneForms f) 0 0 - cochainMap U (exteriorD0 f) 1 (L.cupCorrection hI a.val b.val).1) τ = _
    rw [map_zero]
    change 0 - dZero R _ (-(L.sections τ 0 x * L.contraction hI τ 1 0 b₁)) = _
    rw [zero_sub, map_neg, neg_neg]
  rw [hD, cochainTwo_snd_fst, hw]
  change (L.sections τ 0 x + L.contraction hI τ 1 0 a₁) •
      mapOne (restrictSections f U τ (vertex 1)) (mapOne (L.sections (τ ∘ vertex 1) 0) (b.val.2 (σ ∘ vertex 1))) -
    (L.sections τ 0 y + L.contraction hI τ 1 0 b₁) •
      mapOne (restrictSections f U τ (vertex 0)) (mapOne (L.sections (τ ∘ vertex 0) 0) (a.val.2 (σ ∘ vertex 0))) -
    (mapOne (L.sections τ 0) (x • b₁ - y • a₀) +
      contractDifferenceTwo (L.sections τ 1) (L.sections τ 0) hI (L.congruent τ 1 0) (wedge a₁ b₁)) = _
  rw [L.restrictOne_apply, L.restrictOne_apply]
  exact squareZeroCup_oneForm hI (L.sections τ 0) (L.sections τ 1) (L.congruent τ 1 0)
    x y a₀ a₁ b₁ hx (closed a) (closed b)

/-- The cup of corrected pullbacks and the corrected pullback of the cup
represent the same total class, with the explicit degree-one primitive. -/
theorem cupOneCochain_corrected (a b : cocycles g V) :
    cupOneCochain f U (L.cochainOne hI a.val) (L.cochainOne hI b.val) -
      L.cochainTwo hI (cupOneCochain g V a.val b.val) = D1 f U (L.cupCorrection hI a.val b.val) := by
  refine Prod.ext (funext (L.cupCorrection_functions hI a b))
    (Prod.ext (funext (L.cupCorrection_oneForms hI a b)) (funext fun τ => ?_))
  change wedge (mapOne (L.sections τ 0) (a.val.2 (β ∘ τ)))
      (mapOne (L.sections τ 0) (b.val.2 (β ∘ τ))) -
    mapTwo (L.sections τ 0) (wedge (a.val.2 (β ∘ τ)) (b.val.2 (β ∘ τ))) =
      dOne R (tupleSections f U τ) 0
  rw [mapTwo_wedge, sub_self, map_zero]

variable [Smooth f] [IsSeparated f] [Finite U.I₀] [Smooth g] [IsSeparated g] [Finite V.I₀]

/-- The cup product of degree-one classes commutes with corrected pullback. -/
theorem cupH1_corrected (x y : H1 g V) :
    cupH1ToDegreeTwoQuotient f U (L.pullbackH1 hI x) (L.pullbackH1 hI y) =
      L.degreeTwoQuotientPullback hI (cupH1ToDegreeTwoQuotient g V x y) := by
  obtain ⟨a, rfl⟩ := (boundaries g V).mkQ_surjective x
  obtain ⟨b, rfl⟩ := (boundaries g V).mkQ_surjective y
  simp only [pullbackH1_mk, cupH1ToDegreeTwoQuotient_class, degreeTwoQuotientPullback_class]
  apply sub_eq_zero.mp
  rw [← map_sub]
  change (D1 f U).range.mkQ (cupOneCochain f U (L.cochainOne hI a.val) (L.cochainOne hI b.val) -
    L.cochainTwo hI (cupOneCochain g V a.val b.val)) = 0
  rw [cupOneCochain_corrected, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
  exact LinearMap.mem_range_self _ _

end Langlands.AlgebraicGeometry.AffineCechDeRham.LocalPullbacks
