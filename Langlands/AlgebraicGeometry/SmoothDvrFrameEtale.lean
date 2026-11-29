import Langlands.AlgebraicGeometry.SmoothDvrFrameCharts
import Langlands.CommutativeAlgebra.UniformizerUnitOrder

/-! # Frame determinants along a morphism into a smooth scheme over a discrete valuation ring -/

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite NeronModelInfra

namespace Langlands.AlgebraicGeometry.SmoothDvrFrameCharts

open Langlands.Scheme Langlands.Scheme.Modules
open Langlands.AlgebraicGeometry.SmoothDvrUnitOrder
open Langlands.AlgebraicGeometry.DvrStableNormalization

/-- Transport along two successive squares is transport along the composite square. -/
lemma formTransport_formTransport {X Y Z S T U : Scheme.{u}} (g : X ⟶ Y) (k : Y ⟶ Z)
    (b : U ⟶ T) (c : T ⟶ S) {fX : X ⟶ U} {fY : Y ⟶ T} {fZ : Z ⟶ S}
    (wg : g ≫ fY = fX ≫ b) (wk : k ≫ fZ = fY ≫ c) {W : Z.Opens} {W' : Y.Opens} {V : X.Opens}
    (hW : W' ≤ k ⁻¹ᵁ W) (hV : V ≤ g ⁻¹ᵁ W') (m : Γ(relativeDifferentials fZ, W)) :
    formTransport g b wg hV (formTransport k c wk hW m) =
      formTransport (g ≫ k) (b ≫ c)
        (by rw [Category.assoc, wk, ← Category.assoc, wg, Category.assoc])
        (hV.trans (Scheme.Hom.preimage_mono g hW)) m :=
  (formTransport_comp g k b c wg wk hW hV _ m).symm

lemma le_preimage_comp {X Y Z : Scheme.{u}} {f : X ⟶ Y} {g : Y ⟶ Z} {h : X ⟶ Z}
    (e : f ≫ g = h) {V : X.Opens} {U : Y.Opens} {W : Z.Opens} (hV : V ≤ f ⁻¹ᵁ U)
    (hU : U ≤ g ⁻¹ᵁ W) : V ≤ h ⁻¹ᵁ W := by
  subst e
  exact hV.trans (Scheme.Hom.preimage_mono f hU)

section Algebra

open Langlands.CommutativeAlgebra.UniformizerUnitOrder

variable {A L : Type*} [CommRing A] [CommRing L] [Algebra A L]

/-- **Comparison of orders**: if `π^n · u · b = π^m · u'` in `L = A[1/π]` with `u, u'` units of `A`,
`m ≤ n`, `π` a non-zero-divisor and not a unit of `A`, then `n = m` and `b` is a unit of `A`. -/
theorem eq_and_isUnit_of_zpow_mul_eq (π : A) [IsLocalization.Away π L]
    (hπ : π ∈ nonZeroDivisors A) (hπu : ¬ IsUnit π) {n m : ℤ} (hmn : m ≤ n) (u u' : Aˣ) (b : A)
    (h : ((awayUnit L π ^ n : Lˣ) : L) * algebraMap A L (u : A) * algebraMap A L b =
      ((awayUnit L π ^ m : Lˣ) : L) * algebraMap A L (u' : A)) :
    n = m ∧ IsUnit b := by
  obtain ⟨d, rfl⟩ := Int.exists_add_of_le hmn
  rw [zpow_add, zpow_natCast, Units.val_mul, mul_assoc, mul_assoc] at h
  have h' := (Units.mul_right_inj _).mp h
  rw [Units.val_pow_eq_pow_val, coe_awayUnit, ← map_pow, ← map_mul, ← map_mul] at h'
  have hinj := IsLocalization.injective L (powers_le_nonZeroDivisors hπ)
  have he := hinj h'
  have hu : IsUnit (π ^ d * ((u : A) * b)) := he ▸ u'.isUnit
  have hb : IsUnit b := isUnit_of_mul_isUnit_right (isUnit_of_mul_isUnit_right hu)
  refine ⟨?_, hb⟩
  rcases Nat.eq_zero_or_pos d with hd | hd
  · simp [hd]
  · exact absurd ((isUnit_pow_iff hd.ne').mp (isUnit_of_mul_isUnit_left hu)) hπu

/-- Over the locus where `π` is a unit, an element of `A` whose image in `A[1/π]` is a unit is a
unit. -/
theorem isUnit_of_isUnit_algebraMap (π : A) [IsLocalization.Away π L] (hπ : IsUnit π) {b : A}
    (hb : IsUnit (algebraMap A L b)) : IsUnit b := by
  have H : Submonoid.powers π ≤ IsUnit.submonoid A := by
    rintro y ⟨k, rfl⟩
    exact (IsUnit.mem_submonoid_iff _).mpr (hπ.pow k)
  let e := IsLocalization.atUnits A (Submonoid.powers π) (S := L) H
  rw [← e.commutes b] at hb
  exact (isUnit_map_iff e b).mp hb

end Algebra

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
  (W : Over (Spec (CommRingCat.of R)))
  {κ : Type u} [Fintype κ] [DecidableEq κ]
  (N : W.left → W.left.Opens) (hN : ∀ w, IsAffineOpen (N w))
  (η : ∀ w, Module.Basis κ Γ(W.left, N w) Γ(relativeDifferentials W.hom, N w))
  {Z : Scheme.{u}} (z : Z ⟶ Spec (CommRingCat.of R))

/-! ## Charts of `Z ×_R W` -/

/-- The affine chart `A ×_R N w` of `Z ×_R W`. -/
abbrev prodChart (A : Z.Opens) (w : W.left) : (pullback z W.hom).Opens :=
  pullback.snd z W.hom ⁻¹ᵁ N w ⊓ pullback.fst z W.hom ⁻¹ᵁ A

omit [IsDomain R] [IsDiscreteValuationRing R] [Fintype κ] [DecidableEq κ] in
include hN in
lemma isAffineOpen_prodChart {A : Z.Opens} (hA : IsAffineOpen A) (w : W.left) :
    IsAffineOpen (prodChart W N z A w) :=
  isAffineOpen_of_isPullback (IsPullback.of_hasPullback z W.hom).flip (US := ⊤)
    (fun _ _ => trivial) (fun _ _ => trivial) rfl (isAffineOpen_top _) hA (hN w)

/-- The basis of the relative one-forms of `Z ×_R W ⟶ Z` on `A ×_R N w` obtained from `η w`. -/
def prodBasis {A : Z.Opens} (hA : IsAffineOpen A) (w : W.left) :
    Module.Basis κ Γ(pullback z W.hom, prodChart W N z A w)
      Γ(relativeDifferentials (pullback.fst z W.hom), prodChart W N z A w) :=
  pullbackTransportBasis (IsPullback.of_hasPullback z W.hom).flip (US := ⊤)
    (fun _ _ => trivial) (fun _ _ => trivial) rfl (isAffineOpen_top _) hA (hN w) (η w)

omit [IsDomain R] [IsDiscreteValuationRing R] [Fintype κ] [DecidableEq κ] in
lemma prodBasis_apply {A : Z.Opens} (hA : IsAffineOpen A) (w : W.left) (i : κ) :
    prodBasis W N hN η z hA w i =
      formTransport (pullback.snd z W.hom) z pullback.condition.symm inf_le_left (η w i) :=
  pullbackTransportBasis_apply _ _ _ _ _ _ _ (η w) inf_le_left i

/-! ## Charts of a scheme over `Z` mapping to `W` -/

variable {X : Scheme.{u}} (pZ : X ⟶ Z) (x : X ⟶ W.left) (hx : x ≫ W.hom = pZ ≫ z)

/-- The map `(pZ, x) : X ⟶ Z ×_R W`. -/
abbrev graphMap : X ⟶ pullback z W.hom := pullback.lift pZ x hx.symm

/-- A basis of the relative one-forms of `pZ` on an affine open `G` of `X` lying over a chart
`A ×_R N w` of `Z ×_R W`, when `(pZ, x)` is an open immersion. -/
def sourceBasis [IsOpenImmersion (graphMap W z pZ x hx)] {A : Z.Opens} (hA : IsAffineOpen A)
    (w : W.left) {G : X.Opens} (hG : IsAffineOpen G)
    (h : G ≤ graphMap W z pZ x hx ⁻¹ᵁ prodChart W N z A w) :
    Module.Basis κ Γ(X, G) Γ(relativeDifferentials pZ, G) :=
  etaleTransportBasis (graphMap W z pZ x hx) (fX := pZ) (fY := pullback.fst z W.hom)
    (by rw [pullback.lift_fst, Category.comp_id]) inf_le_right
    (le_preimage_comp (pullback.lift_fst _ _ _) h inf_le_right) h hA
    (isAffineOpen_prodChart W N hN z hA w) hG
    (appLE_formallyEtale_of_isOpenImmersion _ (isAffineOpen_prodChart W N hN z hA w) hG h)
    (prodBasis W N hN η z hA w)

omit [IsDomain R] [IsDiscreteValuationRing R] [Fintype κ] [DecidableEq κ] in
lemma sourceBasis_apply [IsOpenImmersion (graphMap W z pZ x hx)] {A : Z.Opens}
    (hA : IsAffineOpen A) (w : W.left) {G : X.Opens} (hG : IsAffineOpen G)
    (h : G ≤ graphMap W z pZ x hx ⁻¹ᵁ prodChart W N z A w) (i : κ) :
    sourceBasis W N hN η z pZ x hx hA w hG h i =
      formTransport x z hx (le_preimage_comp (pullback.lift_snd _ _ _) h inf_le_left)
        (η w i) := by
  rw [sourceBasis, etaleTransportBasis_apply, prodBasis_apply, formTransport_formTransport]
  exact formTransport_congr (pullback.lift_snd _ _ _) (Category.id_comp _) _ _ _ _ _

/-! ## The generic fibre of `X` -/

/-- `X` as a scheme over `Spec R` through `pZ ≫ z`. -/
abbrev srcOver : Over (Spec (CommRingCat.of R)) := Over.mk (pZ ≫ z)

/-- The generic fibre `X_K` of `X`. -/
abbrev srcFibre : Scheme.{u} := genericFibre K (srcOver z pZ)

/-- The inclusion `X_K ⟶ X`. -/
abbrev srcIncl : srcFibre K z pZ ⟶ X := genericInclusion K (srcOver z pZ)

/-- The structure morphism `X_K ⟶ Spec K`. -/
abbrev srcHom : srcFibre K z pZ ⟶ Spec (CommRingCat.of K) := genericHom K (srcOver z pZ)

/-- The map `X_K ⟶ Z_K` induced by `pZ`. -/
abbrev baseFibreMap : srcFibre K z pZ ⟶ pullback z (specGenericFibreInclusion R K) :=
  pullback.lift (srcIncl K z pZ ≫ pZ) (srcHom K z pZ) (by rw [Category.assoc]; exact pullback.condition)

/-- The map `X_K ⟶ W_K` induced by `x`. -/
abbrev xFibre : srcFibre K z pZ ⟶ genericFibre K W :=
  pullback.lift (srcIncl K z pZ ≫ x) (srcHom K z pZ)
    (by rw [Category.assoc, hx]; exact pullback.condition)

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
lemma xFibre_fst : xFibre K W z pZ x hx ≫ genericInclusion K W = srcIncl K z pZ ≫ x :=
  pullback.lift_fst _ _ _

omit [IsDomain R] [IsDiscreteValuationRing R] in
lemma graphMap_snd : graphMap W z pZ x hx ≫ pullback.snd z W.hom = x :=
  pullback.lift_snd _ _ _

omit [IsDomain R] [IsDiscreteValuationRing R] in
lemma graphMap_fst : graphMap W z pZ x hx ≫ pullback.fst z W.hom = pZ :=
  pullback.lift_fst _ _ _

omit [IsDomain R] [IsDiscreteValuationRing R] [Fintype κ] [DecidableEq κ] in
lemma le_graphMap_snd {A : Z.Opens} {w : W.left} {G : X.Opens}
    (h : G ≤ graphMap W z pZ x hx ⁻¹ᵁ prodChart W N z A w) : G ≤ x ⁻¹ᵁ N w :=
  le_preimage_comp (graphMap_snd W z pZ x hx) h inf_le_left

omit [IsDomain R] [IsDiscreteValuationRing R] [Fintype κ] [DecidableEq κ] in
lemma le_graphMap_fst {A : Z.Opens} {w : W.left} {G : X.Opens}
    (h : G ≤ graphMap W z pZ x hx ⁻¹ᵁ prodChart W N z A w) : G ≤ pZ ⁻¹ᵁ A :=
  le_preimage_comp (graphMap_fst W z pZ x hx) h inf_le_right

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] [Fintype κ]
  [DecidableEq κ] in
lemma srcIncl_le_xFibre {A : Z.Opens} {w : W.left} {G : X.Opens}
    (h : G ≤ graphMap W z pZ x hx ⁻¹ᵁ prodChart W N z A w) :
    srcIncl K z pZ ⁻¹ᵁ G ≤ xFibre K W z pZ x hx ⁻¹ᵁ (genericInclusion K W ⁻¹ᵁ N w) :=
  le_preimage_comp (xFibre_fst K W z pZ x hx).symm le_rfl (le_graphMap_snd W N z pZ x hx h)

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] [Fintype κ]
  [DecidableEq κ] in
lemma srcIncl_le_of_eq {v : X ⟶ W.left} (hv : v ≫ W.hom = pZ ≫ z)
    {vK : srcFibre K z pZ ⟶ genericFibre K W} (hvK : srcIncl K z pZ ≫ v = vK ≫ genericInclusion K W)
    {A : Z.Opens} {w : W.left} {G : X.Opens}
    (h : G ≤ graphMap W z pZ v hv ⁻¹ᵁ prodChart W N z A w) :
    srcIncl K z pZ ⁻¹ᵁ G ≤ vK ⁻¹ᵁ (genericInclusion K W ⁻¹ᵁ N w) :=
  le_preimage_comp hvK le_rfl (le_graphMap_snd W N z pZ v hv h)

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
lemma isPullback_srcIncl :
    IsPullback (srcIncl K z pZ) (baseFibreMap K z pZ) pZ
      (pullback.fst z (specGenericFibreInclusion R K)) :=
  IsPullback.of_bot (by rw [pullback.lift_snd]; exact IsPullback.of_hasPullback _ _)
    (pullback.lift_fst _ _ _).symm (IsPullback.of_hasPullback _ _)

variable (v : X ⟶ W.left) (hv : v ≫ W.hom = pZ ≫ z)

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
/-- **Frame identity on the generic fibre of `X`**. Let `vK : X_K ⟶ W_K` restrict `v` and
transport the members of the frame `E'` like `xK`. On an affine open `G` of `X` lying over charts
`A ×_R N w₁` (through `(pZ, v)`) and `A ×_R N w₂` (through `(pZ, x)`), let `b` be the determinant of
the transports along `(pZ, v)` of the chart basis of `A ×_R N w₁` with respect to the basis of
`Ω_{X/Z}` on `G` transported along `(pZ, x)`. Then on `X_K`, the pullback of the frame determinant
of `w₁` along `vK` times the image of `b` is the pullback of the frame determinant of `w₂` along
`xK`. -/
theorem frameDet_mul_det_eq [IsOpenImmersion (graphMap W z pZ x hx)]
    (E' : SheafOfModules.free (R := (genericFibre K W).ringCatSheaf) κ ≅
      relativeDifferentials (genericHom K W))
    (vK : srcFibre K z pZ ⟶ genericFibre K W)
    (hvK : srcIncl K z pZ ≫ v = vK ≫ genericInclusion K W)
    (hvK' : vK ≫ genericHom K W = srcHom K z pZ)
    (hinv : ∀ (wv : vK ≫ genericHom K W =
        baseFibreMap K z pZ ≫ pullback.snd z (specGenericFibreInclusion R K))
      (wx : xFibre K W z pZ x hx ≫ genericHom K W =
        baseFibreMap K z pZ ≫ pullback.snd z (specGenericFibreInclusion R K))
      {G : (srcFibre K z pZ).Opens} (h : G ≤ vK ⁻¹ᵁ ⊤)
      (h' : G ≤ xFibre K W z pZ x hx ⁻¹ᵁ ⊤) (k : κ),
      formTransport vK (pullback.snd z (specGenericFibreInclusion R K)) wv h
          (globalSectionBasis E' ⊤ k) =
        formTransport (xFibre K W z pZ x hx) (pullback.snd z (specGenericFibreInclusion R K))
          wx h' (globalSectionBasis E' ⊤ k))
    {A : Z.Opens} (hA : IsAffineOpen A) (w₁ w₂ : W.left) {G : X.Opens} (hG : IsAffineOpen G)
    (h₁ : G ≤ graphMap W z pZ v hv ⁻¹ᵁ prodChart W N z A w₁)
    (h₂ : G ≤ graphMap W z pZ x hx ⁻¹ᵁ prodChart W N z A w₂) :
    vK.appLE (genericInclusion K W ⁻¹ᵁ N w₁) (srcIncl K z pZ ⁻¹ᵁ G)
        (srcIncl_le_of_eq K W N z pZ hv hvK h₁)
        (frameDet K W E' (hN w₁) (η w₁) : Γ(genericFibre K W, genericInclusion K W ⁻¹ᵁ N w₁)) *
      (srcIncl K z pZ).appLE G (srcIncl K z pZ ⁻¹ᵁ G) le_rfl
        ((sourceBasis W N hN η z pZ x hx hA w₂ hG h₂).det fun i =>
          formTransport (graphMap W z pZ v hv) (𝟙 Z) (by rw [pullback.lift_fst, Category.comp_id])
            h₁ (prodBasis W N hN η z hA w₁ i)) =
    (xFibre K W z pZ x hx).appLE (genericInclusion K W ⁻¹ᵁ N w₂) (srcIncl K z pZ ⁻¹ᵁ G)
        (srcIncl_le_xFibre K W N z pZ x hx h₂)
        (frameDet K W E' (hN w₂) (η w₂) : Γ(genericFibre K W, genericInclusion K W ⁻¹ᵁ N w₂)) := by
  set ψ := sourceBasis W N hN η z pZ x hx hA w₂ hG h₂
  have HX := isPullback_srcIncl K z pZ
  have : IsAffineHom (pullback.fst z (specGenericFibreInclusion R K)) :=
    MorphismProperty.pullback_fst (P := @IsAffineHom) _ _ inferInstance
  have hAK : IsAffineOpen (pullback.fst z (specGenericFibreInclusion R K) ⁻¹ᵁ A) := hA.preimage _
  have hGA : G ≤ pZ ⁻¹ᵁ A := le_graphMap_fst W N z pZ x hx h₂
  have hVeq : srcIncl K z pZ ⁻¹ᵁ G = srcIncl K z pZ ⁻¹ᵁ G ⊓
      baseFibreMap K z pZ ⁻¹ᵁ (pullback.fst z (specGenericFibreInclusion R K) ⁻¹ᵁ A) :=
    le_antisymm (le_inf le_rfl (le_preimage_comp
      (pullback.lift_fst (srcIncl K z pZ ≫ pZ) (srcHom K z pZ) _).symm le_rfl hGA))
      inf_le_left
  let ψK := pullbackTransportBasis HX le_rfl hGA hVeq hA hAK hG ψ
  have hψK : ∀ i, ψK i = formTransport (srcIncl K z pZ) _ HX.w le_rfl (ψ i) :=
    fun i => pullbackTransportBasis_apply HX le_rfl hGA hVeq hA hAK hG ψ le_rfl i
  have wv : vK ≫ genericHom K W =
      baseFibreMap K z pZ ≫ pullback.snd z (specGenericFibreInclusion R K) := by
    rw [hvK', pullback.lift_snd]
  have wx : xFibre K W z pZ x hx ≫ genericHom K W =
      baseFibreMap K z pZ ≫ pullback.snd z (specGenericFibreInclusion R K) := by
    rw [pullback.lift_snd, pullback.lift_snd]
  have hψ : ∀ i, formTransport (xFibre K W z pZ x hx) _ wx
      (srcIncl_le_xFibre K W N z pZ x hx h₂) (genericBasis K W (hN w₂) (η w₂) i) = ψK i := by
    intro i
    rw [hψK, sourceBasis_apply, genericBasis_apply, formTransport_formTransport,
      formTransport_formTransport]
    exact formTransport_congr (pullback.lift_fst _ _ _) pullback.condition.symm _ _ _ _ _
  have hFI := appLE_det_mul_det_formTransport (pullback.snd z (specGenericFibreInclusion R K))
    E' vK (xFibre K W z pZ x hx) wv wx (srcIncl_le_of_eq K W N z pZ hv hvK h₁)
    (srcIncl_le_xFibre K W N z pZ x hx h₂) (genericBasis K W (hN w₁) (η w₁))
    (genericBasis K W (hN w₂) (η w₂)) ψK hψ
    (fun k => hinv wv wx (fun _ _ => trivial) (fun _ _ => trivial) k)
  let F := formTransport (srcIncl K z pZ) (pullback.fst z (specGenericFibreInclusion R K)) HX.w
    (le_refl (srcIncl K z pZ ⁻¹ᵁ G))
  have hdet := det_comp_semilinear_of_eq F ψ ψK (fun i => (hψK i).symm)
    (fun i => formTransport (graphMap W z pZ v hv) (𝟙 Z)
      (by rw [pullback.lift_fst, Category.comp_id]) h₁ (prodBasis W N hN η z hA w₁ i))
  have hfam : (F ∘ fun i => formTransport (graphMap W z pZ v hv) (𝟙 Z)
      (by rw [pullback.lift_fst, Category.comp_id]) h₁ (prodBasis W N hN η z hA w₁ i)) =
      fun i => formTransport vK (pullback.snd z (specGenericFibreInclusion R K)) wv
        (srcIncl_le_of_eq K W N z pZ hv hvK h₁) (genericBasis K W (hN w₁) (η w₁) i) := by
    funext i
    change formTransport _ _ _ _ (formTransport _ _ _ _ _) = _
    rw [prodBasis_apply, formTransport_formTransport, formTransport_formTransport,
      genericBasis_apply, formTransport_formTransport]
    exact formTransport_congr (by rw [Category.assoc, pullback.lift_snd, hvK])
      (by rw [Category.comp_id, pullback.condition]) _ _ _ _ _
  rw [hfam] at hdet
  rw [hdet] at hFI
  rw [coe_frameDet, coe_frameDet]
  exact hFI

/-! ## Orders along morphisms over `R` -/

omit [IsDomain R] [IsDiscreteValuationRing R] [Fintype κ] [DecidableEq κ] in
/-- A morphism over `R` pulls the restriction of a scalar back to its restriction. -/
lemma appLE_resSec (f : X ⟶ W.left) (hf : f ≫ W.hom = pZ ≫ z) {N' : W.left.Opens}
    {G : X.Opens} (h : G ≤ f ⁻¹ᵁ N') (r : R) :
    f.appLE N' G h (resSec W r N') = resSec (srcOver z pZ) r G := by
  have e1 : f.appLE N' G h (resSec W r N') =
      (f ≫ W.hom).appLE ⊤ G (fun _ _ => trivial) (DvrStableNormalization.sec R r) := by
    rw [resSec, pullSec, Scheme.Hom.appTop, ← CommRingCat.comp_apply, Scheme.Hom.map_appLE,
      ← CommRingCat.comp_apply, Scheme.Hom.comp_appLE]
    try rfl
  have e2 : resSec (srcOver z pZ) r G =
      (pZ ≫ z).appLE ⊤ G (fun _ _ => trivial) (DvrStableNormalization.sec R r) := rfl
  rw [e1, e2, appLE_eq_of_eq hf]

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] [Fintype κ]
  [DecidableEq κ] in
/-- Pulling back along `fK : X_K ⟶ W_K` the image of a section of `W` is the image in `X_K` of its
pullback along `f : X ⟶ W`, when `fK` restricts `f`. -/
lemma appLE_genericInclusion_app (f : X ⟶ W.left) (fK : srcFibre K z pZ ⟶ genericFibre K W)
    (hfK : srcIncl K z pZ ≫ f = fK ≫ genericInclusion K W) {N' : W.left.Opens} {G : X.Opens}
    (h : G ≤ f ⁻¹ᵁ N')
    (h' : srcIncl K z pZ ⁻¹ᵁ G ≤ fK ⁻¹ᵁ (genericInclusion K W ⁻¹ᵁ N')) (a : Γ(W.left, N')) :
    fK.appLE (genericInclusion K W ⁻¹ᵁ N') (srcIncl K z pZ ⁻¹ᵁ G) h'
        ((genericInclusion K W).app N' a) = (srcIncl K z pZ).app G (f.appLE N' G h a) := by
  have e1 : fK.appLE (genericInclusion K W ⁻¹ᵁ N') (srcIncl K z pZ ⁻¹ᵁ G) h'
      ((genericInclusion K W).app N' a) =
      (fK ≫ genericInclusion K W).appLE N' (srcIncl K z pZ ⁻¹ᵁ G) h' a := by
    rw [Scheme.Hom.comp_appLE]
    rfl
  have e2 : (srcIncl K z pZ).app G (f.appLE N' G h a) =
      (srcIncl K z pZ ≫ f).appLE N' (srcIncl K z pZ ⁻¹ᵁ G) (Scheme.Hom.preimage_mono _ h) a := by
    rw [Scheme.Hom.app_eq_appLE, ← CommRingCat.comp_apply, Scheme.Hom.appLE_comp_appLE]
  rw [e1, e2, appLE_eq_of_eq hfK.symm h' (Scheme.Hom.preimage_mono _ h)]

omit [Fintype κ] [DecidableEq κ] in
/-- **Pulling back an order equation**: if `c = π^n · j(u)` on the generic fibre over `N' ⊆ N`,
then its pullback along a restriction `fK` of a morphism `f : X ⟶ W` over `R` is
`π^n · j(f^*u)` on the generic fibre of `X` over `G ⊆ f⁻¹N'`. -/
lemma appLE_eq_of_order {π : R} (hπ : Irreducible π) (f : X ⟶ W.left) (hf : f ≫ W.hom = pZ ≫ z)
    (fK : srcFibre K z pZ ⟶ genericFibre K W)
    (hfK : srcIncl K z pZ ≫ f = fK ≫ genericInclusion K W) {N N' : W.left.Opens} (hN' : N' ≤ N)
    (c : Γ(genericFibre K W, genericInclusion K W ⁻¹ᵁ N)) (n : ℤ) (u : (Γ(W.left, N'))ˣ)
    (hc : (genericFibre K W).presheaf.map (homOfLE (Scheme.Hom.preimage_mono _ hN')).op c =
      ((genPiUnit K W hπ N' ^ n : (Γ(genericFibre K W, genericInclusion K W ⁻¹ᵁ N'))ˣ) :
        Γ(genericFibre K W, genericInclusion K W ⁻¹ᵁ N')) *
        (genericInclusion K W).app N' (u : Γ(W.left, N')))
    {G : X.Opens} (hG : G ≤ f ⁻¹ᵁ N')
    (h : srcIncl K z pZ ⁻¹ᵁ G ≤ fK ⁻¹ᵁ (genericInclusion K W ⁻¹ᵁ N)) :
    fK.appLE (genericInclusion K W ⁻¹ᵁ N) (srcIncl K z pZ ⁻¹ᵁ G) h c =
      ((genPiUnit K (srcOver z pZ) hπ G ^ n :
          (Γ(srcFibre K z pZ, srcIncl K z pZ ⁻¹ᵁ G))ˣ) : Γ(srcFibre K z pZ, srcIncl K z pZ ⁻¹ᵁ G)) *
        (srcIncl K z pZ).app G (f.appLE N' G hG (u : Γ(W.left, N'))) := by
  have h' : srcIncl K z pZ ⁻¹ᵁ G ≤ fK ⁻¹ᵁ (genericInclusion K W ⁻¹ᵁ N') :=
    le_preimage_comp hfK le_rfl hG
  have e1 : fK.appLE (genericInclusion K W ⁻¹ᵁ N) (srcIncl K z pZ ⁻¹ᵁ G) h c =
      fK.appLE (genericInclusion K W ⁻¹ᵁ N') (srcIncl K z pZ ⁻¹ᵁ G) h'
        ((genericFibre K W).presheaf.map (homOfLE (Scheme.Hom.preimage_mono _ hN')).op c) := by
    rw [← CommRingCat.comp_apply, Scheme.Hom.map_appLE]
  have hunit : Units.map (fK.appLE _ _ h').hom.toMonoidHom (genPiUnit K W hπ N') =
      genPiUnit K (srcOver z pZ) hπ G := by
    ext
    change fK.appLE _ _ h' ((genericInclusion K W).app N' (resSec W π N')) =
      (srcIncl K z pZ).app G (resSec (srcOver z pZ) π G)
    rw [appLE_genericInclusion_app K W z pZ f fK hfK hG h', appLE_resSec W z pZ f hf hG π]
  have hpow : fK.appLE _ _ h'
      ((genPiUnit K W hπ N' ^ n : (Γ(genericFibre K W, genericInclusion K W ⁻¹ᵁ N'))ˣ) :
        Γ(genericFibre K W, genericInclusion K W ⁻¹ᵁ N')) =
      ((genPiUnit K (srcOver z pZ) hπ G ^ n : (Γ(srcFibre K z pZ, srcIncl K z pZ ⁻¹ᵁ G))ˣ) :
        Γ(srcFibre K z pZ, srcIncl K z pZ ⁻¹ᵁ G)) := by
    rw [← hunit, ← map_zpow]
    rfl
  rw [e1, hc, map_mul, appLE_genericInclusion_app K W z pZ f fK hfK hG h', hpow]

/-- Every open neighbourhood of a point of a scheme contains an affine open neighbourhood. -/
lemma exists_affine_le {S : Scheme.{u}} {O : S.Opens} {s : S} (hs : s ∈ O) :
    ∃ G : S.Opens, IsAffineOpen G ∧ s ∈ G ∧ G ≤ O := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ := S.isBasis_affineOpens.exists_subset_of_mem_open hs O.2
  exact ⟨V, hV, hxV, hVU⟩

/-- On an open inside the basic open of a global section, the restriction of the section is a
unit. -/
lemma isUnit_res_of_le_basicOpen {S : Scheme.{u}} (f : Γ(S, ⊤)) {G : S.Opens}
    (hG : G ≤ S.basicOpen f) : IsUnit (S.presheaf.map (homOfLE (le_top : G ≤ ⊤)).op f) := by
  have h1 := S.toRingedSpace.isUnit_res_basicOpen f
  have h3 := h1.map (S.presheaf.map (homOfLE hG).op).hom
  convert h3 using 1
  have e : S.presheaf.map (homOfLE (le_top : G ≤ ⊤)).op =
      S.presheaf.map (homOfLE (S.basicOpen_le f)).op ≫ S.presheaf.map (homOfLE hG).op := by
    rw [← Functor.map_comp]
    rfl
  rw [e]
  rfl

omit [IsDomain R] [IsDiscreteValuationRing R] in
/-- On an open inside the basic open of a scalar, the restriction of the scalar is a unit. -/
lemma isUnit_resSec_of_le_basicOpen {Y : Over (Spec (CommRingCat.of R))} (r : R)
    {G : Y.left.Opens} (hG : G ≤ Y.left.basicOpen (pullSec Y r)) : IsUnit (resSec Y r G) :=
  isUnit_res_of_le_basicOpen (pullSec Y r) hG

/-! ## Invertibility of the chart determinant -/

section Order

open Langlands.CommutativeAlgebra.UniformizerUnitOrder

variable [IsOpenImmersion (graphMap W z pZ x hx)]

/-- The determinant comparing, on an affine open `G` of `X`, the transports along `(pZ, v)` of the
chart basis of `A ×_R N w₁` with the basis transported along `(pZ, x)` from `A ×_R N w₂`. -/
def chartDet {A : Z.Opens} (hA : IsAffineOpen A) (w₁ w₂ : W.left) {G : X.Opens}
    (hG : IsAffineOpen G) (h₁ : G ≤ graphMap W z pZ v hv ⁻¹ᵁ prodChart W N z A w₁)
    (h₂ : G ≤ graphMap W z pZ x hx ⁻¹ᵁ prodChart W N z A w₂) : Γ(X, G) :=
  (sourceBasis W N hN η z pZ x hx hA w₂ hG h₂).det fun i =>
    formTransport (graphMap W z pZ v hv) (𝟙 Z) (by rw [pullback.lift_fst, Category.comp_id]) h₁
      (prodBasis W N hN η z hA w₁ i)

variable (E' : SheafOfModules.free (R := (genericFibre K W).ringCatSheaf) κ ≅
      relativeDifferentials (genericHom K W))
    (vK : srcFibre K z pZ ⟶ genericFibre K W)
    (hvK : srcIncl K z pZ ≫ v = vK ≫ genericInclusion K W)
    (hvK' : vK ≫ genericHom K W = srcHom K z pZ)
    (hinv : ∀ (wv : vK ≫ genericHom K W =
        baseFibreMap K z pZ ≫ pullback.snd z (specGenericFibreInclusion R K))
      (wx : xFibre K W z pZ x hx ≫ genericHom K W =
        baseFibreMap K z pZ ≫ pullback.snd z (specGenericFibreInclusion R K))
      {G : (srcFibre K z pZ).Opens} (h : G ≤ vK ⁻¹ᵁ ⊤)
      (h' : G ≤ xFibre K W z pZ x hx ⁻¹ᵁ ⊤) (k : κ),
      formTransport vK (pullback.snd z (specGenericFibreInclusion R K)) wv h
          (globalSectionBasis E' ⊤ k) =
        formTransport (xFibre K W z pZ x hx) (pullback.snd z (specGenericFibreInclusion R K))
          wx h' (globalSectionBasis E' ⊤ k))

include hvK hvK' hinv in
/-- **The special case**: on an affine open `G` containing a point of the special fibre, with
order equations of the frame determinants of `w₁` and `w₂` on neighbourhoods of `v(G)` and
`x(G)` whose orders satisfy `n₂ ≤ n₁`, the orders agree and the chart determinant is a unit. -/
theorem chartDet_special {π : R} (hπ : Irreducible π) [Flat (srcOver z pZ).hom]
    {A : Z.Opens} (hA : IsAffineOpen A) (w₁ w₂ : W.left) {G : X.Opens} (hG : IsAffineOpen G)
    (h₁ : G ≤ graphMap W z pZ v hv ⁻¹ᵁ prodChart W N z A w₁)
    (h₂ : G ≤ graphMap W z pZ x hx ⁻¹ᵁ prodChart W N z A w₂)
    {N₁ N₂ : W.left.Opens} (hN₁ : N₁ ≤ N w₁) (hN₂ : N₂ ≤ N w₂) {n₁ n₂ : ℤ}
    (u₁ : (Γ(W.left, N₁))ˣ) (u₂ : (Γ(W.left, N₂))ˣ)
    (hc₁ : (genericFibre K W).presheaf.map (homOfLE (Scheme.Hom.preimage_mono _ hN₁)).op
        (frameDet K W E' (hN w₁) (η w₁) : Γ(genericFibre K W, genericInclusion K W ⁻¹ᵁ N w₁)) =
      ((genPiUnit K W hπ N₁ ^ n₁ : (Γ(genericFibre K W, genericInclusion K W ⁻¹ᵁ N₁))ˣ) :
        Γ(genericFibre K W, genericInclusion K W ⁻¹ᵁ N₁)) *
        (genericInclusion K W).app N₁ (u₁ : Γ(W.left, N₁)))
    (hc₂ : (genericFibre K W).presheaf.map (homOfLE (Scheme.Hom.preimage_mono _ hN₂)).op
        (frameDet K W E' (hN w₂) (η w₂) : Γ(genericFibre K W, genericInclusion K W ⁻¹ᵁ N w₂)) =
      ((genPiUnit K W hπ N₂ ^ n₂ : (Γ(genericFibre K W, genericInclusion K W ⁻¹ᵁ N₂))ˣ) :
        Γ(genericFibre K W, genericInclusion K W ⁻¹ᵁ N₂)) *
        (genericInclusion K W).app N₂ (u₂ : Γ(W.left, N₂)))
    (hG₁ : G ≤ v ⁻¹ᵁ N₁) (hG₂ : G ≤ x ⁻¹ᵁ N₂) (hle : n₂ ≤ n₁) {y : X} (hy : y ∈ G)
    (hys : (srcOver z pZ).hom y = IsLocalRing.closedPoint R) :
    n₁ = n₂ ∧ IsUnit (chartDet W N hN η z pZ x hx v hv hA w₁ w₂ hG h₁ h₂) := by
  have hid := frameDet_mul_det_eq K W N hN η z pZ x hx v hv E' vK hvK hvK' hinv hA w₁ w₂ hG h₁ h₂
  rw [appLE_eq_of_order K W z pZ hπ v hv vK hvK hN₁ _ n₁ u₁ hc₁ hG₁,
    appLE_eq_of_order K W z pZ hπ x hx (xFibre K W z pZ x hx) (xFibre_fst K W z pZ x hx).symm
      hN₂ _ n₂ u₂ hc₂ hG₂, Scheme.Hom.appLE_eq_app] at hid
  let : Algebra Γ((srcOver z pZ).left, G) Γ(srcFibre K z pZ, srcIncl K z pZ ⁻¹ᵁ G) :=
    ((srcIncl K z pZ).app G).hom.toAlgebra
  have := isLocalization_app K (srcOver z pZ) hπ hG
  have hU : awayUnit Γ(srcFibre K z pZ, srcIncl K z pZ ⁻¹ᵁ G) (resSec (srcOver z pZ) π G) =
      genPiUnit K (srcOver z pZ) hπ G := Units.ext rfl
  exact eq_and_isUnit_of_zpow_mul_eq (L := Γ(srcFibre K z pZ, srcIncl K z pZ ⁻¹ᵁ G))
    (resSec (srcOver z pZ) π G) (resSec_mem_nonZeroDivisors (srcOver z pZ) hπ hG)
    (not_isUnit_resSec (srcOver z pZ) hπ hy hys) hle
    (Units.map (v.appLE N₁ G hG₁).hom.toMonoidHom u₁)
    (Units.map (x.appLE N₂ G hG₂).hom.toMonoidHom u₂) _ (by rw [hU]; exact hid)

include hvK hvK' hinv in
/-- **The generic case**: on an affine open `G` on which the uniformizer is a unit, the chart
determinant is a unit. -/
theorem chartDet_generic {π : R} (hπ : Irreducible π)
    {A : Z.Opens} (hA : IsAffineOpen A) (w₁ w₂ : W.left) {G : X.Opens} (hG : IsAffineOpen G)
    (h₁ : G ≤ graphMap W z pZ v hv ⁻¹ᵁ prodChart W N z A w₁)
    (h₂ : G ≤ graphMap W z pZ x hx ⁻¹ᵁ prodChart W N z A w₂)
    (hu : IsUnit (resSec (srcOver z pZ) π G)) :
    IsUnit (chartDet W N hN η z pZ x hx v hv hA w₁ w₂ hG h₁ h₂) := by
  have hid := frameDet_mul_det_eq K W N hN η z pZ x hx v hv E' vK hvK hvK' hinv hA w₁ w₂ hG h₁ h₂
  rw [Scheme.Hom.appLE_eq_app] at hid
  let : Algebra Γ((srcOver z pZ).left, G) Γ(srcFibre K z pZ, srcIncl K z pZ ⁻¹ᵁ G) :=
    ((srcIncl K z pZ).app G).hom.toAlgebra
  have := isLocalization_app K (srcOver z pZ) hπ hG
  have h2 := (frameDet K W E' (hN w₂) (η w₂)).isUnit.map
    ((xFibre K W z pZ x hx).appLE _ _ (srcIncl_le_xFibre K W N z pZ x hx h₂)).hom
  rw [← hid] at h2
  exact isUnit_of_isUnit_algebraMap (L := Γ(srcFibre K z pZ, srcIncl K z pZ ⁻¹ᵁ G)) _ hu
    (isUnit_of_mul_isUnit_right h2)

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] [Fintype κ]
  [DecidableEq κ] [IsOpenImmersion (graphMap W z pZ x hx)] in
/-- A point lies in the preimage of the chart `A ×_R N w` under `(pZ, f)` as soon as `pZ` maps it
into `A` and `f` maps it into `N w`. -/
lemma mem_graphMap_prodChart {f : X ⟶ W.left} (hf : f ≫ W.hom = pZ ≫ z) {A : Z.Opens}
    {w : W.left} {y : X} (hA : pZ.base y ∈ A) (hw : f.base y ∈ N w) :
    y ∈ graphMap W z pZ f hf ⁻¹ᵁ prodChart W N z A w := by
  refine ⟨?_, ?_⟩
  · change (pullback.snd z W.hom) ((graphMap W z pZ f hf) y) ∈ N w
    rw [← Scheme.Hom.comp_apply, graphMap_snd]
    exact hw
  · change (pullback.fst z W.hom) ((graphMap W z pZ f hf) y) ∈ A
    rw [← Scheme.Hom.comp_apply, graphMap_fst]
    exact hA

omit [IsDomain R] [IsDiscreteValuationRing R] in
/-- **Jacobian criterion on a chart**: if the chart determinant is a unit, the ring map of
`(pZ, v)` from the chart `A ×_R N w₁` to `G` is formally étale. -/
theorem formallyEtale_of_isUnit_chartDet {A : Z.Opens} (hA : IsAffineOpen A) (w₁ w₂ : W.left)
    {G : X.Opens} (hG : IsAffineOpen G)
    (h₁ : G ≤ graphMap W z pZ v hv ⁻¹ᵁ prodChart W N z A w₁)
    (h₂ : G ≤ graphMap W z pZ x hx ⁻¹ᵁ prodChart W N z A w₂)
    (hsm : (pZ.appLE A G (le_graphMap_fst W N z pZ x hx h₂)).hom.FormallySmooth)
    (hb : IsUnit (chartDet W N hN η z pZ x hx v hv hA w₁ w₂ hG h₁ h₂)) :
    ((graphMap W z pZ v hv).appLE (prodChart W N z A w₁) G h₁).hom.FormallyEtale := by
  obtain ⟨hli, hsp⟩ := (sourceBasis W N hN η z pZ x hx hA w₂ hG h₂).is_basis_iff_det.mpr hb
  exact formallyEtale_of_formTransport_basis (graphMap W z pZ v hv)
    (by rw [pullback.lift_fst, Category.comp_id]) inf_le_right
    (le_graphMap_fst W N z pZ x hx h₂) h₁ hA (isAffineOpen_prodChart W N hN z hA w₁) hG hsm
    (prodBasis W N hN η z hA w₁) (Module.Basis.mk hli hsp.ge)
    (fun i => Module.Basis.mk_apply hli hsp.ge i)

include hvK hvK' hinv in
/-- **Pointwise conclusion**: let `U` and `n₀` be as produced by `exists_frame_minimal_open`, and
suppose `x` maps `X` into `U`. Then every point `y` of `X` is mapped by `v` into `U`, and has an
affine open neighbourhood `G` lying over an affine chart `D` of `Z ×_R W` such that the ring map
of `(pZ, v)` from `D` to `G` is formally étale. -/
theorem mem_and_exists_formallyEtale [Smooth pZ] [Flat (srcOver z pZ).hom] {π : R}
    (hπ : Irreducible π) [Smooth W.hom] (hNw : ∀ w, w ∈ N w) (U : W.left.Opens) (n₀ : ℤ)
    (hU₁ : ∀ w, W.hom w ≠ IsLocalRing.closedPoint R → w ∈ U)
    (hU₃ : ∀ w, W.hom w = IsLocalRing.closedPoint R → ∀ n : ℤ,
      IsOrderAt K W hπ (frameDet K W E' (hN w) (η w) :
        Γ(genericFibre K W, genericInclusion K W ⁻¹ᵁ N w)) w n →
      n₀ ≤ n ∧ (w ∈ U ↔ n = n₀))
    (hxU : ∀ y, x y ∈ U) (y : X) :
    v y ∈ U ∧ ∃ (UT : Z.Opens) (D : (pullback z W.hom).Opens) (G : X.Opens)
      (_ : IsAffineOpen UT) (_ : IsAffineOpen D) (_ : IsAffineOpen G) (_ : y ∈ G)
      (_ : D ≤ pullback.fst z W.hom ⁻¹ᵁ UT) (_ : G ≤ pZ ⁻¹ᵁ UT)
      (h : G ≤ graphMap W z pZ v hv ⁻¹ᵁ D),
      ((graphMap W z pZ v hv).appLE D G h).hom.FormallyEtale := by
  obtain ⟨A, hA, hyA, -⟩ := exists_affine_le (O := ⊤) (s := pZ y) trivial
  have hy₁ := mem_graphMap_prodChart W N z pZ hv (A := A) hyA (hNw (v y))
  have hy₂ := mem_graphMap_prodChart W N z pZ hx (A := A) hyA (hNw (x y))
  have hpt : ∀ (f : X ⟶ W.left), f ≫ W.hom = pZ ≫ z → W.hom (f y) = (srcOver z pZ).hom y :=
    fun f hf => by rw [← Scheme.Hom.comp_apply, hf]; rfl
  by_cases hs : (srcOver z pZ).hom y = IsLocalRing.closedPoint R
  · have hs₁ := (hpt v hv).trans hs
    have hs₂ := (hpt x hx).trans hs
    obtain ⟨n₁, hn₁⟩ := exists_isOrderAt K W hπ (hN (v y)) (frameDet K W E' (hN (v y)) (η (v y)))
      (hNw (v y)) hs₁
    obtain ⟨n₂, hn₂⟩ := exists_isOrderAt K W hπ (hN (x y)) (frameDet K W E' (hN (x y)) (η (x y)))
      (hNw (x y)) hs₂
    have hn₂₀ : n₂ = n₀ := ((hU₃ (x y) hs₂ n₂ hn₂).2).mp (hxU y)
    have hle : n₂ ≤ n₁ := hn₂₀ ▸ (hU₃ (v y) hs₁ n₁ hn₁).1
    obtain ⟨N₁, -, hw₁N₁, hN₁, u₁, hc₁⟩ := id hn₁
    obtain ⟨N₂, -, hw₂N₂, hN₂, u₂, hc₂⟩ := id hn₂
    obtain ⟨G, hG, hyG, hGO⟩ := exists_affine_le (s := y)
      (O := (graphMap W z pZ v hv ⁻¹ᵁ prodChart W N z A (v y) ⊓
        graphMap W z pZ x hx ⁻¹ᵁ prodChart W N z A (x y)) ⊓ (v ⁻¹ᵁ N₁ ⊓ x ⁻¹ᵁ N₂))
      ⟨⟨hy₁, hy₂⟩, ⟨hw₁N₁, hw₂N₂⟩⟩
    have h₁ := hGO.trans (inf_le_left.trans inf_le_left)
    have h₂ := hGO.trans (inf_le_left.trans inf_le_right)
    obtain ⟨heq, hb⟩ := chartDet_special K W N hN η z pZ x hx v hv E' vK hvK hvK' hinv hπ hA
      (v y) (x y) hG h₁ h₂ hN₁ hN₂ u₁ u₂ hc₁ hc₂ (hGO.trans (inf_le_right.trans inf_le_left))
      (hGO.trans (inf_le_right.trans inf_le_right)) hle hyG hs
    exact ⟨((hU₃ (v y) hs₁ n₁ hn₁).2).mpr (heq.trans hn₂₀), A, prodChart W N z A (v y), G, hA,
      isAffineOpen_prodChart W N hN z hA (v y), hG, hyG, inf_le_right,
      le_graphMap_fst W N z pZ x hx h₂, h₁,
      formallyEtale_of_isUnit_chartDet W N hN η z pZ x hx v hv hA (v y) (x y) hG h₁ h₂
        (appLE_formallySmooth_of_smooth pZ hA hG _) hb⟩
  · have hyB : y ∈ (srcOver z pZ).left.basicOpen (pullSec (srcOver z pZ) π) :=
      (mem_basicOpen_pullSec_iff (srcOver z pZ) hπ y).mpr hs
    obtain ⟨G, hG, hyG, hGO⟩ := exists_affine_le (s := y)
      (O := (graphMap W z pZ v hv ⁻¹ᵁ prodChart W N z A (v y) ⊓
        graphMap W z pZ x hx ⁻¹ᵁ prodChart W N z A (x y)) ⊓
        (srcOver z pZ).left.basicOpen (pullSec (srcOver z pZ) π)) ⟨⟨hy₁, hy₂⟩, hyB⟩
    have h₁ := hGO.trans (inf_le_left.trans inf_le_left)
    have h₂ := hGO.trans (inf_le_left.trans inf_le_right)
    have hb := chartDet_generic K W N hN η z pZ x hx v hv E' vK hvK hvK' hinv hπ hA (v y) (x y)
      hG h₁ h₂ (isUnit_resSec_of_le_basicOpen π (hGO.trans inf_le_right))
    exact ⟨hU₁ (v y) (fun h => hs ((hpt v hv).symm.trans h)), A, prodChart W N z A (v y), G, hA,
      isAffineOpen_prodChart W N hN z hA (v y), hG, hyG, inf_le_right,
      le_graphMap_fst W N z pZ x hx h₂, h₁,
      formallyEtale_of_isUnit_chartDet W N hN η z pZ x hx v hv hA (v y) (x y) hG h₁ h₂
        (appLE_formallySmooth_of_smooth pZ hA hG _) hb⟩

include hvK hvK' hinv in
/-- **Flatness of the graph**: under the hypotheses of `mem_and_exists_formallyEtale`, `v` maps
`X` into `U` and `(pZ, v) : X ⟶ Z ×_R W` is flat. -/
theorem mem_and_flat [Smooth pZ] [Flat (srcOver z pZ).hom] {π : R}
    (hπ : Irreducible π) [Smooth W.hom] (hNw : ∀ w, w ∈ N w) (U : W.left.Opens) (n₀ : ℤ)
    (hU₁ : ∀ w, W.hom w ≠ IsLocalRing.closedPoint R → w ∈ U)
    (hU₃ : ∀ w, W.hom w = IsLocalRing.closedPoint R → ∀ n : ℤ,
      IsOrderAt K W hπ (frameDet K W E' (hN w) (η w) :
        Γ(genericFibre K W, genericInclusion K W ⁻¹ᵁ N w)) w n →
      n₀ ≤ n ∧ (w ∈ U ↔ n = n₀))
    (hxU : ∀ y, x y ∈ U) :
    (∀ y, v y ∈ U) ∧ Flat (graphMap W z pZ v hv) := by
  have H := mem_and_exists_formallyEtale K W N hN η z pZ x hx v hv E' vK hvK hvK' hinv hπ hNw U
    n₀ hU₁ hU₃ hxU
  have : LocallyOfFiniteType (pullback.fst z W.hom) :=
    MorphismProperty.pullback_fst (P := @LocallyOfFiniteType) _ _ inferInstance
  refine ⟨fun y => (H y).1, flat_of_formallyEtale_appLE (graphMap W z pZ v hv) pZ
    (pullback.fst z W.hom) (graphMap_fst W z pZ v hv) fun y => ?_⟩
  obtain ⟨-, -, D, G, -, hD, hG, hy, -, -, h, he⟩ := H y
  exact ⟨D, G, hD, hG, hy, h, he⟩

end Order

end Langlands.AlgebraicGeometry.SmoothDvrFrameCharts
