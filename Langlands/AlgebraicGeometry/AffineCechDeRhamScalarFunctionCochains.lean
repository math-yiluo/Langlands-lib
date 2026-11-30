import Langlands.AlgebraicGeometry.AffineCechDeRhamScalarSections

/-! # Scalar extension of the function Čech cochains -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Opposite TopologicalSpace AlgebraicGeometry
open Langlands.Cohomology
open Langlands.AlgebraicGeometry.Modules.CechResolution.AllSeq (inter)
open Langlands.AlgebraicGeometry.SmoothProperConnectedGlobalFunctionsProof (appLE_congr_hom)
open scoped TensorProduct

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 400000

namespace Langlands.AlgebraicGeometry.AffineCechDeRham

variable {R : Type u} [CommRing R] {X : Scheme.{u}} (f : X ⟶ Spec (CommRingCat.of R))
  (T : Type u) [CommRing T] [Algebra R T] (U : Scheme.AffineOpenCover.{u} X)

private lemma scalarOpens_affine (i : U.I₀) :
    IsAffineOpen (scalarProjection f T ⁻¹ᵁ coverOpens U i) := by
  let : IsAffineHom (scalarBaseMap (R := R) T) := isAffineHom_of_isAffine _
  let : IsAffineHom (scalarProjection f T) := MorphismProperty.pullback_fst
    (P := @IsAffineHom) _ _ inferInstance
  exact (isAffineOpen_opensRange (U.f i)).preimage _

private lemma scalarOpens_cover : ⨆ i, scalarProjection f T ⁻¹ᵁ coverOpens U i = ⊤ := by
  rw [← (scalarProjection f T).preimage_iSup, show ⨆ i, coverOpens U i = ⊤ from
    U.openCover.iSup_opensRange, Scheme.Hom.preimage_top]

/-- The affine cover of the actual scalar extension by inverse images of the original opens. -/
abbrev scalarAffineCover : Scheme.AffineOpenCover.{u} (scalarScheme f T) :=
  affineCoverOfOpens (fun i => scalarProjection f T ⁻¹ᵁ coverOpens U i)
    (scalarOpens_affine f T U) (scalarOpens_cover f T U)

@[simp]
lemma coverOpens_scalarAffineCover (i : U.I₀) :
    coverOpens (scalarAffineCover f T U) i = scalarProjection f T ⁻¹ᵁ coverOpens U i :=
  coverOpens_affineCoverOfOpens _ (scalarOpens_affine f T U) (scalarOpens_cover f T U) i

instance [Finite U.I₀] : Finite (scalarAffineCover f T U).I₀ := inferInstanceAs (Finite U.I₀)

lemma inter_scalarAffineCover {p : ℕ} (σ : Fin (p + 1) → U.I₀) :
    inter (coverOpens (scalarAffineCover f T U)) σ =
      scalarProjection f T ⁻¹ᵁ inter (coverOpens U) σ := by
  ext x
  change x ∈ inter (coverOpens (scalarAffineCover f T U)) σ ↔
    x ∈ scalarProjection f T ⁻¹ᵁ inter (coverOpens U) σ
  rw [Scheme.Hom.mem_preimage, Cech.mem_inter, Cech.mem_inter]
  simp only [coverOpens_scalarAffineCover, Scheme.Hom.mem_preimage]

private abbrev scalarCechPull (p : ℕ) :=
  Cech.pull (scalarProjection f T) (coverOpens U) (coverOpens (scalarAffineCover f T U))
    id (fun i => (coverOpens_scalarAffineCover f T U i).le) p

/-- On each cochain degree, pullback along the scalar extension of the base
is semilinear over its base algebra map. -/
def scalarPullFunctions (p : ℕ) : Cochains U (functions f) p →ₛₗ[algebraMap R T]
    Cochains (scalarAffineCover f T U) (functions (scalarStructure f T)) p where
  toFun := scalarCechPull f T U p
  map_add' a b := by
    funext σ
    exact map_add (scalarSectionMap f T _ _ (inter_scalarAffineCover f T U σ).le) (a σ) (b σ)
  map_smul' r a := by
    funext σ
    let A := (sectionAlgebras f).obj (op (inter (coverOpens U) σ))
    let B := (sectionAlgebras (scalarStructure f T)).obj
      (op (inter (coverOpens (scalarAffineCover f T U)) σ))
    let v := scalarSectionMap f T _ _ (inter_scalarAffineCover f T U σ).le
    change v (algebraMap R A r * (show A from a σ)) = algebraMap T B (algebraMap R T r) * v (a σ)
    rw [map_mul, scalarSectionMap_commutes]

lemma scalarPullFunctions_apply (p : ℕ) (c : Cochains U (functions f) p) (σ) :
    scalarPullFunctions f T U p c σ =
      scalarSectionMap f T _ _ (inter_scalarAffineCover f T U σ).le (c σ) := rfl

lemma scalarPullFunctions_cechD (p : ℕ) (c : Cochains U (functions f) p) :
    scalarPullFunctions f T U (p + 1) (cechD U (functions f) p c) =
      cechD (scalarAffineCover f T U) (functions (scalarStructure f T)) p
        (scalarPullFunctions f T U p c) :=
  (Cech.d_pull (scalarProjection f T) (fun i => (coverOpens_scalarAffineCover f T U i).le) p c).symm

variable [IsSeparated f] [Finite U.I₀]

/-- Taking the finite product of affine section comparisons identifies the
scalar extension of each cochain term with that of the scalar extension scheme. -/
def scalarFunctionCochainEquiv (p : ℕ) : T ⊗[R] Cochains U (functions f) p ≃ₗ[T]
    Cochains (scalarAffineCover f T U) (functions (scalarStructure f T)) p := by
  classical
  letI := Fintype.ofFinite U.I₀
  let A (σ : Fin (p + 1) → U.I₀) := (sectionAlgebras f).obj (op (inter (coverOpens U) σ))
  exact (TensorProduct.piRight R T T (fun σ : Fin (p + 1) → U.I₀ => A σ)).trans
    (LinearEquiv.piCongrRight fun σ => (scalarSectionEquiv f T _ _
      (isAffineOpen_inter f U σ) (inter_scalarAffineCover f T U σ)).toLinearEquiv)

@[simp]
lemma scalarFunctionCochainEquiv_tmul (p : ℕ) (t : T) (c : Cochains U (functions f) p) :
    scalarFunctionCochainEquiv f T U p (t ⊗ₜ[R] c) = t • scalarPullFunctions f T U p c := by
  funext σ
  exact scalarSectionEquiv_tmul f T _ _ (isAffineOpen_inter f U σ)
    (inter_scalarAffineCover f T U σ) t (c σ)

/-- The scalar comparison in each function cochain degree intertwines the Čech differential. -/
lemma scalarFunctionCochainEquiv_cechD (p : ℕ) (x : T ⊗[R] Cochains U (functions f) p) :
    scalarFunctionCochainEquiv f T U (p + 1) ((cechD U (functions f) p).baseChange T x) =
    cechD (scalarAffineCover f T U) (functions (scalarStructure f T)) p
      (scalarFunctionCochainEquiv f T U p x) := by
  induction x using TensorProduct.inductionOn with
  | tmul a c => simp only [LinearMap.baseChange_tmul, scalarFunctionCochainEquiv_tmul, map_smul,
      scalarPullFunctions_cechD]
  | add x y hx hy => simp only [map_add, hx, hy]

omit [IsSeparated f] [Finite U.I₀] in
/-- Compatible index assignments persist in commuting squares after scalar extension. -/
lemma scalarCover_le_preimage (a : X ⟶ X) (a' : scalarScheme f T ⟶ scalarScheme f T)
    (he : a' ≫ scalarProjection f T = scalarProjection f T ≫ a)
    (β : U.I₀ → U.I₀) (hβ : ∀ i, coverOpens U i ≤ a ⁻¹ᵁ coverOpens U (β i))
    (i : U.I₀) : coverOpens (scalarAffineCover f T U) i ≤
      a' ⁻¹ᵁ coverOpens (scalarAffineCover f T U) (β i) := by
  rw [coverOpens_scalarAffineCover, coverOpens_scalarAffineCover, ← Scheme.Hom.comp_preimage,
    he, Scheme.Hom.comp_preimage]
  exact (scalarProjection f T).preimage_mono (hβ i)

omit [IsSeparated f] [Finite U.I₀] in
lemma scalarPullFunctions_pullFunctions
    (a : X ⟶ X) (ha : a ≫ f = f)
    (a' : scalarScheme f T ⟶ scalarScheme f T) (ha' : a' ≫ scalarStructure f T = scalarStructure f T)
    (he : a' ≫ scalarProjection f T = scalarProjection f T ≫ a)
    (β : U.I₀ → U.I₀) (hβ : ∀ i, coverOpens U i ≤ a ⁻¹ᵁ coverOpens U (β i))
    (p : ℕ) (c : Cochains U (functions f) p) :
    scalarPullFunctions f T U p (pullFunctions a ha β hβ p c) =
      pullFunctions a' ha' β (scalarCover_le_preimage f T U a a' he β hβ) p
        (scalarPullFunctions f T U p c) := by
  let V := coverOpens (scalarAffineCover f T U)
  let hβ' := scalarCover_le_preimage f T U a a' he β hβ
  change scalarCechPull f T U p (Cech.pull a (coverOpens U) (coverOpens U) β hβ p c) =
    Cech.pull a' V V β hβ' p (scalarCechPull f T U p c)
  unfold scalarCechPull
  rw [Cech.pull_comp, Cech.pull_comp]
  funext σ
  rw [Cech.pull_apply, Cech.pull_apply, appLE_congr_hom he]
  rfl

/-- Scalar extension of function cochains commutes with pullback in a commuting square. -/
lemma scalarFunctionCochainEquiv_pullFunctions
    (a : X ⟶ X) (ha : a ≫ f = f)
    (a' : scalarScheme f T ⟶ scalarScheme f T) (ha' : a' ≫ scalarStructure f T = scalarStructure f T)
    (he : a' ≫ scalarProjection f T = scalarProjection f T ≫ a)
    (β : U.I₀ → U.I₀) (hβ : ∀ i, coverOpens U i ≤ a ⁻¹ᵁ coverOpens U (β i))
    (p : ℕ) (x : T ⊗[R] Cochains U (functions f) p) :
    scalarFunctionCochainEquiv f T U p ((pullFunctions a ha β hβ p).baseChange T x) =
      pullFunctions a' ha' β (scalarCover_le_preimage f T U a a' he β hβ) p
        (scalarFunctionCochainEquiv f T U p x) := by
  induction x using TensorProduct.inductionOn with
  | tmul t c =>
    simp only [LinearMap.baseChange_tmul, scalarFunctionCochainEquiv_tmul, map_smul,
      scalarPullFunctions_pullFunctions f T U a ha a' ha' he β hβ p c]
  | add x y hx hy => simp only [map_add, hx, hy]

end Langlands.AlgebraicGeometry.AffineCechDeRham
