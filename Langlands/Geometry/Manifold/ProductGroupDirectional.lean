import Langlands.Geometry.Manifold.SmoothGroupHomLie

/-! # Invariant directional derivatives in independent group variables

On a product `G × G'` of real Lie groups, the invariant derivative along `(X, 0)` or `(0, Y)`
is the invariant derivative of the section in the corresponding factor, and derivatives in
the two factors commute on smooth functions, also for iterated derivatives along words. -/

noncomputable section

open scoped ContDiff Manifold

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Geometry.Manifold

variable {E E' : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {G G' : Type*} [Group G] [TopologicalSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
  [Group G'] [TopologicalSpace G'] [ChartedSpace E' G'] [LieGroup 𝓘(ℝ, E') ∞ G']

local notation "MI" => 𝓘(ℝ, E)
local notation "MI'" => 𝓘(ℝ, E')
local notation "I₂" => (MI).prod (MI')
local notation "IC" => 𝓘(ℝ, ℂ)
local notation "L" => GroupLieAlgebra MI G
local notation "L'" => GroupLieAlgebra MI' G'

/-- In the first factor, the product-group directional derivative is the
directional derivative of the first-variable section. -/
theorem groupDirectionalValue_prod_fst (X : L) {f : G × G' → ℂ}
    (hf : ContMDiff I₂ IC ∞ f) (g : G) (h : G') :
    groupDirectionalValue I₂ (X, 0) f (g, h) =
      groupDirectionalValue MI X (fun x => f (x, h)) g := by
  let j := MonoidHom.inl G G'
  let F (z : G × G') := f ((1, h) * z)
  have hF : ContMDiff I₂ IC ∞ F := hf.comp (contMDiff_const.mul contMDiff_id)
  have hj : ContMDiff MI I₂ ∞ j := contMDiff_id.prodMk contMDiff_const
  have hjX : groupHomTangent MI I₂ j X = (X, 0) := by
    change mfderiv MI I₂ (fun x : G => (x, (1 : G'))) 1 X = _
    rw [mfderiv_prod_left]
    rfl
  have he := groupDirectionalValue_comp_hom MI I₂ j hj X hF g
  rw [hjX, groupDirectionalValue_leftTranslation] at he
  simpa only [F, j, MonoidHom.inl_apply, Prod.mk_mul_mk, one_mul, mul_one] using he.symm

/-- In the second factor, the product-group directional derivative is the
directional derivative of the second-variable section. -/
theorem groupDirectionalValue_prod_snd (Y : L') {f : G × G' → ℂ}
    (hf : ContMDiff I₂ IC ∞ f) (g : G) (h : G') :
    groupDirectionalValue I₂ (0, Y) f (g, h) =
      groupDirectionalValue MI' Y (fun y => f (g, y)) h := by
  let j := MonoidHom.inr G G'
  let F (z : G × G') := f ((g, 1) * z)
  have hF : ContMDiff I₂ IC ∞ F := hf.comp (contMDiff_const.mul contMDiff_id)
  have hj : ContMDiff MI' I₂ ∞ j := contMDiff_const.prodMk contMDiff_id
  have hjY : groupHomTangent MI' I₂ j Y = (0, Y) := by
    change mfderiv MI' I₂ (fun y : G' => ((1 : G), y)) 1 Y = _
    rw [mfderiv_prod_right]
    rfl
  have he := groupDirectionalValue_comp_hom MI' I₂ j hj Y hF h
  rw [hjY, groupDirectionalValue_leftTranslation] at he
  simpa only [F, j, MonoidHom.inr_apply, Prod.mk_mul_mk, one_mul, mul_one] using he.symm

section Commutation

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [T2Space G] [T2Space G']

set_option maxHeartbeats 1600000 in
/-- Invariant derivatives in different factors of a product commute.
The Lie bracket of the two product tangent vectors vanishes by both
projections. -/
theorem groupDirectionalValue_prod_commute (X : L) (Y : L') {f : G × G' → ℂ}
    (hf : ContMDiff I₂ IC ∞ f) :
    groupDirectionalValue I₂ (X, 0) (groupDirectionalValue I₂ (0, Y) f) =
      groupDirectionalValue I₂ (0, Y) (groupDirectionalValue I₂ (X, 0) f) := by
  let : LieGroup MI (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)
  let : LieGroup MI' (minSmoothness ℝ 3) G' := LieGroup.of_le (n := ∞) (by simp)
  let U : GroupLieAlgebra I₂ (G × G') := (X, 0)
  let V : GroupLieAlgebra I₂ (G × G') := (0, Y)
  have hfst (W : GroupLieAlgebra I₂ (G × G')) :
      groupHomTangent I₂ MI (MonoidHom.fst G G') W = (W : E × E').1 := by
    change mfderiv I₂ MI Prod.fst 1 W = _
    rw [mfderiv_fst]
    rfl
  have hsnd (W : GroupLieAlgebra I₂ (G × G')) :
      groupHomTangent I₂ MI' (MonoidHom.snd G G') W = (W : E × E').2 := by
    change mfderiv I₂ MI' Prod.snd 1 W = _
    rw [mfderiv_snd]
    rfl
  let B : GroupLieAlgebra I₂ (G × G') := ⁅U, V⁆
  have hbr₁ : (B : E × E').1 = 0 := by
    have h := groupHomTangent_lie_of_separating I₂ MI (MonoidHom.fst G G') contMDiff_fst
      (eq_zero_of_forall_mvfderiv_eq_zero MI (1 : G)) U V
    simp only [hfst] at h
    change (B : E × E').1 = ⁅X, (0 : L)⁆ at h
    have hzero : (⁅X, (0 : L)⁆ : L) = 0 := lie_zero X
    exact h.trans hzero
  have hbr₂ : (B : E × E').2 = 0 := by
    have h := groupHomTangent_lie_of_separating I₂ MI' (MonoidHom.snd G G') contMDiff_snd
      (eq_zero_of_forall_mvfderiv_eq_zero MI' (1 : G')) U V
    simp only [hsnd] at h
    change (B : E × E').2 = ⁅(0 : L'), Y⁆ at h
    have hzero : (⁅(0 : L'), Y⁆ : L') = 0 := zero_lie Y
    exact h.trans hzero
  have hbr : ⁅U, V⁆ = 0 := show B = 0 from Prod.ext hbr₁ hbr₂
  funext p
  have he := groupDirectionalValue_commutator_of_vectorFieldCommutator I₂
    (smoothVectorFieldCommutator_proof (I := I₂) (M := G × G')) U V hf p
  rw [hbr] at he
  change mvfderiv I₂ (fun u => f (p * u)) 1 0 = _ at he
  exact sub_eq_zero.mp (he.symm.trans (map_zero _))

end Commutation

local notation "D₁" => fun w f => List.foldr (fun X h => groupDirectionalValue I₂ (X, 0) h) f w
local notation "D₂" => fun w f => List.foldr (fun Y h => groupDirectionalValue I₂ (0, Y) h) f w
local notation "word[" J "]" => fun w f => List.foldr (groupDirectionalValue J) f w

/-- Iterated first-factor derivatives of a smooth function are smooth. -/
theorem contMDiff_foldr_groupDirectionalValue_prod_fst (w : List L) {f : G × G' → ℂ}
    (hf : ContMDiff I₂ IC ∞ f) : ContMDiff I₂ IC ∞ (D₁ w f) := by
  induction w with
  | nil => exact hf
  | cons X w ih => exact contMDiff_groupDirectionalValue I₂ (X, 0) ih

/-- Iterated second-factor derivatives of a smooth function are smooth. -/
theorem contMDiff_foldr_groupDirectionalValue_prod_snd (w : List L') {f : G × G' → ℂ}
    (hf : ContMDiff I₂ IC ∞ f) : ContMDiff I₂ IC ∞ (D₂ w f) := by
  induction w with
  | nil => exact hf
  | cons Y w ih => exact contMDiff_groupDirectionalValue I₂ (0, Y) ih

/-- A word of first-factor derivatives evaluates by the same word on the first section. -/
theorem foldr_groupDirectionalValue_prod_fst (w : List L) {f : G × G' → ℂ}
    (hf : ContMDiff I₂ IC ∞ f) (g : G) (h : G') :
    D₁ w f (g, h) = word[MI] w (fun x => f (x, h)) g := by
  induction w generalizing g with
  | nil => rfl
  | cons X w ih =>
    change groupDirectionalValue I₂ (X, 0) (D₁ w f) (g, h) =
      groupDirectionalValue MI X (word[MI] w (fun x => f (x, h))) g
    rw [groupDirectionalValue_prod_fst X (contMDiff_foldr_groupDirectionalValue_prod_fst w hf),
      funext ih]

/-- A word of second-factor derivatives evaluates by the same word on the second section. -/
theorem foldr_groupDirectionalValue_prod_snd (w : List L') {f : G × G' → ℂ}
    (hf : ContMDiff I₂ IC ∞ f) (g : G) (h : G') :
    D₂ w f (g, h) = word[MI'] w (fun y => f (g, y)) h := by
  induction w generalizing h with
  | nil => rfl
  | cons Y w ih =>
    change groupDirectionalValue I₂ (0, Y) (D₂ w f) (g, h) =
      groupDirectionalValue MI' Y (word[MI'] w (fun y => f (g, y))) h
    rw [groupDirectionalValue_prod_snd Y (contMDiff_foldr_groupDirectionalValue_prod_snd w hf),
      funext ih]

variable [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] [T2Space G] [T2Space G']

/-- Invariant derivative words in the two factors commute on smooth functions. -/
theorem foldr_groupDirectionalValue_prod_commute (u : List L) (v : List L')
    {f : G × G' → ℂ} (hf : ContMDiff I₂ IC ∞ f) :
    D₁ u (D₂ v f) = D₂ v (D₁ u f) := by
  have hsingle (X : L) (w : List L') :
      ∀ {p : G × G' → ℂ}, ContMDiff I₂ IC ∞ p →
      groupDirectionalValue I₂ (X, 0) (D₂ w p) = D₂ w (groupDirectionalValue I₂ (X, 0) p) := by
    induction w with
    | nil => intros; rfl
    | cons Y w ih =>
      intro p hp
      simp only [List.foldr_cons]
      rw [groupDirectionalValue_prod_commute X Y (contMDiff_foldr_groupDirectionalValue_prod_snd w hp),
        ih hp]
  induction u with
  | nil => rfl
  | cons X u ih =>
    exact (congrArg (groupDirectionalValue I₂ (X, 0)) ih).trans
      (hsingle X v (contMDiff_foldr_groupDirectionalValue_prod_fst u hf))

end Langlands.Geometry.Manifold
