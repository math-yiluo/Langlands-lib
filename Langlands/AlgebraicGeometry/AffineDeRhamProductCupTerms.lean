import Langlands.AlgebraicGeometry.AffineDeRhamProductCupPullback
import Langlands.AlgebraicGeometry.AffineCechDeRhamCupOne

/-! # The four cochain terms of the geometric cross cup -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.Cohomology
open Langlands.AlgebraicGeometry.Modules.CechResolution.AllSeq (inter)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000

namespace Langlands.AlgebraicGeometry.AffineCechDeRham

open RelativeForms

section TupleCongruence

variable {R : Type u} [CommRing R] {X Y : Scheme.{u}}
  {f : X ⟶ Spec (CommRingCat.of R)} {g : Y ⟶ Spec (CommRingCat.of R)}
  {U : Scheme.AffineOpenCover.{u} Y} {W : X.Opens}
  (a : X ⟶ Y) (ha : a ≫ g = f) {p : ℕ} {σ τ : Fin (p + 1) → U.I₀}
  (h : σ = τ) (hσ : W ≤ a ⁻¹ᵁ inter (coverOpens U) σ)
  (hτ : W ≤ a ⁻¹ᵁ inter (coverOpens U) τ)

include h in
private lemma functionPullback_tuple_congr (c : Cochains U (functions g) p) :
    sectionAlgHomOver a ha hσ (c σ) = sectionAlgHomOver a ha hτ (c τ) := by
  subst τ
  rfl

include h in
private lemma oneFormPullback_tuple_congr (c : Cochains U (oneForms g) p) :
    mapOne (sectionAlgHomOver a ha hσ) (c σ) =
      mapOne (sectionAlgHomOver a ha hτ) (c τ) := by
  subst τ
  rfl

end TupleCongruence

variable {R : Type u} [CommRing R] {X Y P : Scheme.{u}}
  {πX : X ⟶ Spec (CommRingCat.of R)} {πY : Y ⟶ Spec (CommRingCat.of R)}
  {p₁ : P ⟶ X} {p₂ : P ⟶ Y} {πP : P ⟶ Spec (CommRingCat.of R)}
  (hπ : p₁ ≫ πX = πP) (hP : IsPullback p₁ p₂ πX πY)
  (U : Scheme.AffineOpenCover.{u} X) (V : Scheme.AffineOpenCover.{u} Y)

local notation "W" => productAffineCover hP U V
local notation "hfst" => productAffineCover_le_fstPreimage hP U V
local notation "hsnd" => productAffineCover_le_sndPreimage hP U V
local notation "hp₂" => hP.w.symm.trans hπ

/-- The first projection pulls back the ordinary cochain of degree one. -/
def productFstC1 (x : C1 πX U) : C1 πP (W) :=
  (pullFunctions (U := W) (V := U) p₁ hπ Prod.fst (hfst) 1 x.1,
    pullOneForms (U := W) (V := U) p₁ hπ Prod.fst (hfst) 0 x.2)

/-- The second projection pulls back the ordinary cochain of degree one. -/
def productSndC1 (y : C1 πY V) : C1 πP (W) :=
  (pullFunctions (U := W) (V := V) p₂ (hp₂) Prod.snd (hsnd) 1 y.1,
    pullOneForms (U := W) (V := V) p₂ (hp₂) Prod.snd (hsnd) 0 y.2)

private lemma fstFunction_front {p q : ℕ} (σ : Fin (p + q + 1) → (W).I₀)
    (θ : Fin (p + 1) → Fin (p + q + 1))
    (h : frontTuple U V (p := p) (q := q) σ = (Prod.fst ∘ σ) ∘ θ)
    (c : Cochains U (functions πX) p) :
    productFrontSectionMap hπ hP U V p q σ (c (frontTuple U V (p := p) (q := q) σ)) =
      restrictCochain (functions πP) (pullFunctions (U := W) (V := U) p₁ hπ Prod.fst (hfst) p c) σ θ :=
  (functionPullback_tuple_congr p₁ hπ h _ _ c).trans
    (restrictCochain_pullFunctions (U := W) (V := U) p₁ hπ Prod.fst (hfst) c σ θ).symm

private lemma sndFunction_back {p q : ℕ} (σ : Fin (p + q + 1) → (W).I₀)
    (θ : Fin (q + 1) → Fin (p + q + 1))
    (h : backTuple U V (p := p) (q := q) σ = (Prod.snd ∘ σ) ∘ θ)
    (c : Cochains V (functions πY) q) :
    productBackSectionMap hπ hP U V p q σ (c (backTuple U V (p := p) (q := q) σ)) =
      restrictCochain (functions πP) (pullFunctions (U := W) (V := V) p₂ (hp₂) Prod.snd (hsnd) q c) σ θ :=
  (functionPullback_tuple_congr p₂ (hp₂) h _ _ c).trans
    (restrictCochain_pullFunctions (U := W) (V := V) p₂ (hp₂) Prod.snd (hsnd) c σ θ).symm

private lemma fstOneForm_front {p q : ℕ} (σ : Fin (p + q + 1) → (W).I₀)
    (θ : Fin (p + 1) → Fin (p + q + 1))
    (h : frontTuple U V (p := p) (q := q) σ = (Prod.fst ∘ σ) ∘ θ)
    (c : Cochains U (oneForms πX) p) :
    mapOne (productFrontSectionMap hπ hP U V p q σ) (c (frontTuple U V (p := p) (q := q) σ)) =
      restrictCochain (oneForms πP) (pullOneForms (U := W) (V := U) p₁ hπ Prod.fst (hfst) p c) σ θ :=
  (oneFormPullback_tuple_congr p₁ hπ h _ _ c).trans
    (restrictCochain_pullOneForms (U := W) (V := U) p₁ hπ Prod.fst (hfst) c σ θ).symm

private lemma sndOneForm_back {p q : ℕ} (σ : Fin (p + q + 1) → (W).I₀)
    (θ : Fin (q + 1) → Fin (p + q + 1))
    (h : backTuple U V (p := p) (q := q) σ = (Prod.snd ∘ σ) ∘ θ)
    (c : Cochains V (oneForms πY) q) :
    mapOne (productBackSectionMap hπ hP U V p q σ) (c (backTuple U V (p := p) (q := q) σ)) =
      restrictCochain (oneForms πP) (pullOneForms (U := W) (V := V) p₂ (hp₂) Prod.snd (hsnd) q c) σ θ :=
  (oneFormPullback_tuple_congr p₂ (hp₂) h _ _ c).trans
    (restrictCochain_pullOneForms (U := W) (V := V) p₂ (hp₂) Prod.snd (hsnd) c σ θ).symm

private lemma restrictCochain_id {p : ℕ} (F : (P.Opens)ᵒᵖ ⥤ ModuleCat.{u} R)
    (c : Cochains (W) F p) (σ : Fin (p + 1) → (W).I₀) :
    restrictCochain F c σ id = c σ := by
  change F.map (homOfLE (le_refl (inter (coverOpens (W)) σ))).op (c σ) = c σ
  exact ConcreteCategory.congr_hom (F.map_id _) _

variable [IsSeparated πX] [IsSeparated πY]
  (x₀ : Cochains U (exteriorForms πX 0) 1) (x₁ : Cochains U (exteriorForms πX 1) 0)
  (y₀ : Cochains V (exteriorForms πY 0) 1) (y₁ : Cochains V (exteriorForms πY 1) 0)

local notation "X₀" => cochainMap U (Iso.hom (exteriorFormsZeroIso πX)) 1 x₀
local notation "X₁" => cochainMap U (Iso.hom (exteriorFormsOneIso πX)) 0 x₁
local notation "Y₀" => cochainMap V (Iso.hom (exteriorFormsZeroIso πY)) 1 y₀
local notation "Y₁" => cochainMap V (Iso.hom (exteriorFormsOneIso πY)) 0 y₁

/-- In ordinary coordinates the four products, with their total signs,
are the cup of the pullbacks along the two projections. -/
theorem productCrossCupCochain :
    cupOneCochain πP (W)
        (productFstC1 hπ hP U V (X₀, X₁)) (productSndC1 hπ hP U V (Y₀, Y₁)) =
      (cochainMap (W) (exteriorFormsZeroIso πP).hom 2
        (affineProductExteriorCochain hπ hP U V 1 1 0 0 x₀ y₀),
       cochainMap (W) (exteriorFormsOneIso πP).hom 1
          (affineProductExteriorCochain hπ hP U V 1 0 0 1 x₀ y₁) -
        cochainMap (W) (exteriorFormsOneIso πP).hom 1
          (affineProductExteriorCochain hπ hP U V 0 1 1 0 x₁ y₀),
       cochainMap (W) (exteriorFormsTwoIso πP).hom 0
         (affineProductExteriorCochain hπ hP U V 0 0 1 1 x₁ y₁)) := by
  apply Prod.ext
  · funext σ
    have h₀ := affineProductExteriorCochain_zero_zero hπ hP U V 1 1 x₀ y₀ σ
    have hl := fstFunction_front hπ hP U V (p := 1) (q := 1) σ (2 : Fin 3).succAbove
      (funext fun i => by fin_cases i <;> rfl) (X₀)
    have hr := sndFunction_back hπ hP U V (p := 1) (q := 1) σ (0 : Fin 3).succAbove
      (funext fun i => by fin_cases i <;> rfl) (Y₀)
    exact (h₀.trans (congrArg₂ (· * ·) hl hr)).symm
  · apply Prod.ext
    · funext σ
      have h₀ := affineProductExteriorCochain_zero_one hπ hP U V 1 0 x₀ y₁ σ
      have h₁ := affineProductExteriorCochain_one_zero hπ hP U V 0 1 x₁ y₀ σ
      have hl := fstFunction_front hπ hP U V (p := 1) (q := 0) σ id
        (funext fun i => by fin_cases i <;> rfl) (X₀)
      have hr := sndOneForm_back hπ hP U V (p := 1) (q := 0) σ (vertex 1)
        (funext fun i => by fin_cases i; rfl) (Y₁)
      rw [restrictCochain_id] at hl
      have hl' := fstOneForm_front hπ hP U V (p := 0) (q := 1) σ (vertex 0)
        (funext fun i => by fin_cases i; rfl) (X₁)
      have hr' := sndFunction_back hπ hP U V (p := 0) (q := 1) σ id
        (funext fun i => by fin_cases i <;> rfl) (Y₀)
      rw [restrictCochain_id] at hr'
      exact (congrArg₂ (· - ·) (h₀.trans (congrArg₂ (· • ·) hl hr))
        (h₁.trans (congrArg₂ (· • ·) hr' hl'))).symm
    · funext σ
      have h₀ := affineProductExteriorCochain_one_one hπ hP U V 0 0 x₁ y₁ σ
      have hl := fstOneForm_front hπ hP U V (p := 0) (q := 0) σ id
        (funext fun i => by fin_cases i; rfl) (X₁)
      have hr := sndOneForm_back hπ hP U V (p := 0) (q := 0) σ id
        (funext fun i => by fin_cases i; rfl) (Y₁)
      rw [restrictCochain_id] at hl hr
      exact (h₀.trans (congrArg₂ wedge hl hr)).symm

end Langlands.AlgebraicGeometry.AffineCechDeRham
