import Langlands.AlgebraicGeometry.AffineCechDeRhamSquareZeroPullback

/-! # Corrected pullback in total degree two -/

noncomputable section

universe u

open CategoryTheory Opposite AlgebraicGeometry
open Langlands.AlgebraicGeometry.Modules.CechResolution.AllSeq (inter inter_le_comp)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

namespace Langlands.AlgebraicGeometry.AffineCechDeRham.LocalPullbacks

open RelativeForms

variable {R : Type u} [CommRing R] {X Y : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of R)} {g : Y ⟶ Spec (CommRingCat.of R)}
  {U : Scheme.AffineOpenCover.{u} X} {V : Scheme.AffineOpenCover.{u} Y}
  {I : Ideal R} {β : U.I₀ → V.I₀} (L : LocalPullbacks (f := f) (g := g) (U := U) (V := V) I β)
  (hI : I * I = ⊥)

/-- Pullback in total degree two with the contraction correction of the
mixed component on triples and of chart two-forms on pairs. -/
def cochainTwo : C2 g V →ₗ[R] C2 f U := by
  let a : C2 g V →ₗ[R] Cochains V (functions g) 2 := LinearMap.fst _ _ _
  let b : C2 g V →ₗ[R] Cochains V (oneForms g) 1 := (LinearMap.fst _ _ _).comp (LinearMap.snd _ _ _)
  let c : C2 g V →ₗ[R] Cochains V (twoForms g) 0 := (LinearMap.snd _ _ _).comp (LinearMap.snd _ _ _)
  let fa : Cochains V (functions g) 2 →ₗ[R] Cochains U (functions f) 2 :=
    LinearMap.pi fun τ => (L.sections τ 0).toLinearMap.comp (LinearMap.proj (β ∘ τ))
  let cb : Cochains V (oneForms g) 1 →ₗ[R] Cochains U (functions f) 2 :=
    LinearMap.pi fun τ =>
      (restrictBase R (L.sections τ 1) (L.contraction hI τ 1 0)).comp
        (((oneForms g).map (homOfLE (inter_le_comp (β ∘ τ) (0 : Fin 3).succAbove)).op).hom.comp
          (LinearMap.proj ((β ∘ τ) ∘ (0 : Fin 3).succAbove)))
  let fb : Cochains V (oneForms g) 1 →ₗ[R] Cochains U (oneForms f) 1 :=
    LinearMap.pi fun τ => (restrictBase R (L.sections τ 0) (mapOne (L.sections τ 0))).comp
      (LinearMap.proj (β ∘ τ))
  let cc : Cochains V (twoForms g) 0 →ₗ[R] Cochains U (oneForms f) 1 :=
    LinearMap.pi fun τ =>
      (restrictBase R (L.sections τ 1)
        (contractDifferenceTwo (L.sections τ 1) (L.sections τ 0) hI (L.congruent τ 1 0))).comp
          (((twoForms g).map (homOfLE (inter_le_comp (β ∘ τ) (vertex 1))).op).hom.comp
            (LinearMap.proj ((β ∘ τ) ∘ vertex 1)))
  let fc : Cochains V (twoForms g) 0 →ₗ[R] Cochains U (twoForms f) 0 :=
    LinearMap.pi fun τ => (restrictBase R (L.sections τ 0) (mapTwo (L.sections τ 0))).comp
      (LinearMap.proj (β ∘ τ))
  exact (fa.comp a - cb.comp b).prod ((fb.comp b + cc.comp c).prod (fc.comp c))

lemma cochainTwo_fst (z : C2 g V) (τ : Fin 3 → U.I₀) :
    (L.cochainTwo hI z).1 τ = L.sections τ 0 (z.1 (β ∘ τ)) -
      L.contraction hI τ 1 0 (restrictCochain (oneForms g) z.2.1 (β ∘ τ) (0 : Fin 3).succAbove) := rfl

lemma cochainTwo_snd_fst (z : C2 g V) (τ : Fin 2 → U.I₀) :
    (L.cochainTwo hI z).2.1 τ = mapOne (L.sections τ 0) (z.2.1 (β ∘ τ)) +
      contractDifferenceTwo (L.sections τ 1) (L.sections τ 0) hI (L.congruent τ 1 0)
        (restrictCochain (twoForms g) z.2.2 (β ∘ τ) (vertex 1)) := rfl

lemma cochainTwo_snd_snd (z : C2 g V) (τ : Fin 1 → U.I₀) :
    (L.cochainTwo hI z).2.2 τ = mapTwo (L.sections τ 0) (z.2.2 (β ∘ τ)) := rfl

private lemma cochainTwo_D1_functions (z : C1 g V) (τ : Fin 3 → U.I₀) :
    (L.cochainTwo hI (D1 g V z)).1 τ = (D1 f U (L.cochainOne hI z)).1 τ := by
  let σ := β ∘ τ
  let θ₀ := (0 : Fin 3).succAbove
  let θ₁ := (1 : Fin 3).succAbove
  let θ₂ := (2 : Fin 3).succAbove
  let r₀ := restrictSections g V σ θ₀
  let r₁ := restrictSections g V σ θ₁
  let r₂ := restrictSections g V σ θ₂
  let x₀ : tupleSections g V (σ ∘ θ₀) := z.1 (σ ∘ θ₀)
  let x₁ : tupleSections g V (σ ∘ θ₁) := z.1 (σ ∘ θ₁)
  let x₂ : tupleSections g V (σ ∘ θ₂) := z.1 (σ ∘ θ₂)
  let y₁ : Ω[(tupleSections g V σ)⁄R] := restrictCochain (oneForms g) z.2 σ (vertex 1)
  let y₂ : Ω[(tupleSections g V σ)⁄R] := restrictCochain (oneForms g) z.2 σ (vertex 2)
  have hd : restrictCochain (oneForms g) (D1 g V z).2.1 σ θ₀ =
      y₂ - y₁ - dZero R _ (r₀ x₀) := by
    let db : Ω[(tupleSections g V (σ ∘ θ₀))⁄R] := cechD V (oneForms g) 0 z.2 (σ ∘ θ₀)
    have hb : db = restrictCochain (oneForms g) z.2 (σ ∘ θ₀) (vertex 1) -
        restrictCochain (oneForms g) z.2 (σ ∘ θ₀) (vertex 0) :=
      cechD_zero_apply (oneForms g) z.2 (σ ∘ θ₀)
    change mapOne r₀ (db - dZero R _ x₀) = _
    rw [hb, map_sub, map_sub]
    rw [show mapOne r₀ (dZero R _ x₀) = dZero R _ (r₀ x₀) from mapOne_d r₀ x₀]
    have h₁ : mapOne r₀ (restrictCochain (oneForms g) z.2 (σ ∘ θ₀) (vertex 0)) = y₁ :=
      restrictOne_vertex z.2 σ θ₀ 0
    have h₂ : mapOne r₀ (restrictCochain (oneForms g) z.2 (σ ∘ θ₀) (vertex 1)) = y₂ :=
      restrictOne_vertex z.2 σ θ₀ 1
    rw [h₁, h₂]
  rw [cochainTwo_fst, hd]
  change L.sections τ 0 (cechD V (functions g) 1 z.1 σ) -
    L.contraction hI τ 1 0 (y₂ - y₁ - dZero R _ (r₀ x₀)) =
      cechD U (functions f) 1 (L.cochainOne hI z).1 τ
  rw [cechD_one_apply, cechD_one_apply]
  simp only [restrictCochain, cochainOne_fst]
  change L.sections τ 0 (r₀ x₀ - r₁ x₁ + r₂ x₂) -
      L.contraction hI τ 1 0 (y₂ - y₁ - dZero R _ (r₀ x₀)) =
    restrictSections f U τ θ₀ (L.sections (τ ∘ θ₀) 0 x₀ +
      L.contraction hI (τ ∘ θ₀) 1 0 (restrictCochain (oneForms g) z.2 (σ ∘ θ₀) (vertex 1))) -
    restrictSections f U τ θ₁ (L.sections (τ ∘ θ₁) 0 x₁ +
      L.contraction hI (τ ∘ θ₁) 1 0 (restrictCochain (oneForms g) z.2 (σ ∘ θ₁) (vertex 1))) +
    restrictSections f U τ θ₂ (L.sections (τ ∘ θ₂) 0 x₂ +
      L.contraction hI (τ ∘ θ₂) 1 0 (restrictCochain (oneForms g) z.2 (σ ∘ θ₂) (vertex 1)))
  simp only [map_add, map_sub, L.restrictSections_apply, L.restrictSections_contraction]
  have hv₀ : mapOne r₀ (restrictCochain (oneForms g) z.2 (σ ∘ θ₀) (vertex 1)) = y₂ :=
    restrictOne_vertex z.2 σ θ₀ 1
  have hv₁ : mapOne r₁ (restrictCochain (oneForms g) z.2 (σ ∘ θ₁) (vertex 1)) = y₂ :=
    restrictOne_vertex z.2 σ θ₁ 1
  have hv₂ : mapOne r₂ (restrictCochain (oneForms g) z.2 (σ ∘ θ₂) (vertex 1)) = y₁ :=
    restrictOne_vertex z.2 σ θ₂ 1
  rw [hv₀, hv₁, hv₂]
  let f₀ := L.sections τ 0
  let f₁ := L.sections τ 1
  let c₂₁ := L.contraction hI τ 2 1
  let c₂₀ := L.contraction hI τ 2 0
  let c₁₀ := L.contraction hI τ 1 0
  change f₀ (r₀ x₀) - f₀ (r₁ x₁) + f₀ (r₂ x₂) -
      (c₁₀ y₂ - c₁₀ y₁ - c₁₀ (dZero R _ (r₀ x₀))) =
    (f₁ (r₀ x₀) + c₂₁ y₂) - (f₀ (r₁ x₁) + c₂₀ y₂) + (f₀ (r₂ x₂) + c₁₀ y₁)
  have hc : c₁₀ (dZero R _ (r₀ x₀)) = f₁ (r₀ x₀) - f₀ (r₀ x₀) :=
    contractDifferenceOne_d _ _ hI (L.congruent τ 1 0) (r₀ x₀)
  have htel : c₂₁ y₂ + c₁₀ y₂ = c₂₀ y₂ :=
    contractDifferenceOne_telescopes _ _ hI (L.congruent τ 2 1) _
      (L.congruent τ 1 0) (L.congruent τ 2 0) y₂
  rw [hc, ← htel]
  abel

private lemma cochainTwo_D1_oneForms (z : C1 g V) (τ : Fin 2 → U.I₀) :
    (L.cochainTwo hI (D1 g V z)).2.1 τ = (D1 f U (L.cochainOne hI z)).2.1 τ := by
  let σ := β ∘ τ
  let x : tupleSections g V σ := z.1 σ
  let y₀ : Ω[(tupleSections g V σ)⁄R] := restrictCochain (oneForms g) z.2 σ (vertex 0)
  let y₁ : Ω[(tupleSections g V σ)⁄R] := restrictCochain (oneForms g) z.2 σ (vertex 1)
  have hj : restrictCochain (twoForms g) (D1 g V z).2.2 σ (vertex 1) = dOne R _ y₁ :=
    (dOne_natural (restrictSections g V σ (vertex 1)) _).symm
  rw [cochainTwo_snd_fst, hj]
  let db : Ω[(tupleSections g V σ)⁄R] := cechD V (oneForms g) 0 z.2 σ
  let db' : Ω[(tupleSections f U τ)⁄R] := cechD U (oneForms f) 0 (L.cochainOne hI z).2 τ
  let a' : tupleSections f U τ := (L.cochainOne hI z).1 τ
  have hb : db = y₁ - y₀ := cechD_zero_apply (oneForms g) z.2 σ
  have hb' : db' = restrictCochain (oneForms f) (L.cochainOne hI z).2 τ (vertex 1) -
      restrictCochain (oneForms f) (L.cochainOne hI z).2 τ (vertex 0) :=
    cechD_zero_apply (oneForms f) (L.cochainOne hI z).2 τ
  have ha' : a' = L.sections τ 0 x + L.contraction hI τ 1 0 y₁ := L.cochainOne_fst hI z τ
  change mapOne (L.sections τ 0) (db - dZero R _ x) +
      contractDifferenceTwo (L.sections τ 1) (L.sections τ 0) hI (L.congruent τ 1 0) (dOne R _ y₁) =
    db' - dZero R _ a'
  rw [hb, hb', ha']
  let f₀ := L.sections τ 0
  let f₁ := L.sections τ 1
  let c := L.contraction hI τ 1 0
  change mapOne f₀ (y₁ - y₀ - dZero R _ x) +
      contractDifferenceTwo f₁ f₀ hI (L.congruent τ 1 0) (dOne R _ y₁) =
    mapOne (restrictSections f U τ (vertex 1)) (mapOne (L.sections (τ ∘ vertex 1) 0) (z.2 (σ ∘ vertex 1))) -
      mapOne (restrictSections f U τ (vertex 0)) (mapOne (L.sections (τ ∘ vertex 0) 0) (z.2 (σ ∘ vertex 0))) -
      dZero R _ (f₀ x + c y₁)
  rw [L.restrictOne_apply, L.restrictOne_apply]
  have h := mapOne_sub_eq_d_contract_add_contract_d f₁ f₀ hI (L.congruent τ 1 0) y₁
  change _ = mapOne f₁ y₁ - mapOne f₀ y₀ - dZero R _ (f₀ x + c y₁)
  have hdx : mapOne f₀ (dZero R _ x) = dZero R _ (f₀ x) := mapOne_d f₀ x
  have hh : mapOne f₁ y₁ = mapOne f₀ y₁ +
      (dZero R _ (c y₁) + contractDifferenceTwo f₁ f₀ hI (L.congruent τ 1 0) (dOne R _ y₁)) := by
    change mapOne f₁ y₁ - mapOne f₀ y₁ = _ at h
    rw [← h]
    abel
  rw [map_sub, map_sub, hdx, map_add, hh]
  abel

/-- The corrected pullback commutes with the total differential out of degree one. -/
lemma cochainTwo_D1 (z : C1 g V) :
    L.cochainTwo hI (D1 g V z) = D1 f U (L.cochainOne hI z) := by
  refine Prod.ext (funext (L.cochainTwo_D1_functions hI z))
    (Prod.ext (funext (L.cochainTwo_D1_oneForms hI z)) (funext fun τ => ?_))
  exact (dOne_natural (L.sections τ 0) (z.2 (β ∘ τ))).symm

/-- Corrected degree-two pullback on total cochains modulo total boundaries. -/
def degreeTwoQuotientPullback : (C2 g V ⧸ (D1 g V).range) →ₗ[R] (C2 f U ⧸ (D1 f U).range) :=
  (D1 g V).range.liftQ ((D1 f U).range.mkQ.comp (L.cochainTwo hI)) (by
    rintro _ ⟨z, rfl⟩
    change (D1 f U).range.mkQ (L.cochainTwo hI (D1 g V z)) = 0
    rw [cochainTwo_D1, Submodule.mkQ_apply, Submodule.Quotient.mk_eq_zero]
    exact LinearMap.mem_range_self _ _)

@[simp]
lemma degreeTwoQuotientPullback_class (z : C2 g V) :
    L.degreeTwoQuotientPullback hI ((D1 g V).range.mkQ z) =
      (D1 f U).range.mkQ (L.cochainTwo hI z) := rfl

end Langlands.AlgebraicGeometry.AffineCechDeRham.LocalPullbacks
