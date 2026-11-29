import Langlands.AlgebraicGeometry.SmoothDvrUnitOrder
import Langlands.AlgebraicGeometry.FormTransportDet
import Langlands.AlgebraicGeometry.FormTransportKaehler
import Langlands.AlgebraicGeometry.SmoothDifferentialsFiniteLocalBasisRank
import Langlands.AlgebraicGeometry.FormallyEtaleChartFlat

/-! # Frame determinants on charts of a smooth scheme over a discrete valuation ring -/

noncomputable section

universe u

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite NeronModelInfra

namespace Langlands.AlgebraicGeometry.SmoothDvrFrameCharts

open Langlands.Scheme Langlands.Scheme.Modules
open Langlands.AlgebraicGeometry.SmoothDvrUnitOrder
open Langlands.AlgebraicGeometry.DvrStableNormalization
open Langlands.CommutativeAlgebra.UniformizerUnitOrder

/-! ## Restriction of bases of relative one-forms -/

lemma appLE_id_apply {X : Scheme.{u}} {U V : X.Opens} (e : V ≤ (𝟙 X) ⁻¹ᵁ U) (a : Γ(X, U)) :
    Scheme.Hom.appLE (𝟙 X) U V e a = X.presheaf.map (homOfLE e).op a := by
  change (Scheme.Hom.app (𝟙 X) U ≫ X.presheaf.map (homOfLE e).op) a = _
  simp only [Scheme.Hom.id_app, Category.id_comp]
  rfl

/-- The restriction of a basis of the relative one-forms on an affine open to a smaller affine
open, for a morphism to an affine scheme. -/
def restrictBasis {X S : Scheme.{u}} [IsAffine S] (f : X ⟶ S) {N N' : X.Opens}
    (hN : IsAffineOpen N) (hN' : IsAffineOpen N') (h : N' ≤ N) {κ : Type*}
    (η : Module.Basis κ Γ(X, N) Γ(relativeDifferentials f, N)) :
    Module.Basis κ Γ(X, N') Γ(relativeDifferentials f, N') :=
  etaleTransportBasis (𝟙 X) (fX := f) (fY := f) (by simp) (UT := ⊤) (fun _ _ => trivial)
    (fun _ _ => trivial) h (isAffineOpen_top S) hN hN'
    (appLE_formallyEtale_of_isOpenImmersion (𝟙 X) hN hN' h) η

lemma restrictBasis_apply {X S : Scheme.{u}} [IsAffine S] (f : X ⟶ S) {N N' : X.Opens}
    (hN : IsAffineOpen N) (hN' : IsAffineOpen N') (h : N' ≤ N) {κ : Type*}
    (η : Module.Basis κ Γ(X, N) Γ(relativeDifferentials f, N)) (i : κ) :
    restrictBasis f hN hN' h η i = (relativeDifferentials f).presheaf.map (homOfLE h).op (η i) := by
  rw [restrictBasis, etaleTransportBasis_apply, formTransport_id]
  rfl

/-! ## Bases on the generic fibre -/

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
  (Y : Over (Spec (CommRingCat.of R)))

/-- The structure morphism of the generic fibre. -/
abbrev genericHom : genericFibre K Y ⟶ Spec (CommRingCat.of K) :=
  pullback.snd Y.hom (specGenericFibreInclusion R K)

/-- A basis of the relative one-forms of `Y` over an affine open `N`, transported to the generic
fibre over the preimage of `N`. -/
def genericBasis {N : Y.left.Opens} (hN : IsAffineOpen N) {κ : Type*}
    (η : Module.Basis κ Γ(Y.left, N) Γ(relativeDifferentials Y.hom, N)) :
    Module.Basis κ Γ(genericFibre K Y, genericInclusion K Y ⁻¹ᵁ N)
      Γ(relativeDifferentials (genericHom K Y), genericInclusion K Y ⁻¹ᵁ N) :=
  pullbackTransportBasis (IsPullback.of_hasPullback Y.hom (specGenericFibreInclusion R K))
    (US := ⊤) (UT := ⊤) (fun _ _ => trivial) (fun _ _ => trivial)
    (le_antisymm (le_inf le_rfl (fun _ _ => trivial)) inf_le_left)
    (isAffineOpen_top _) (isAffineOpen_top _) hN η

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
lemma genericBasis_apply {N : Y.left.Opens} (hN : IsAffineOpen N) {κ : Type*}
    (η : Module.Basis κ Γ(Y.left, N) Γ(relativeDifferentials Y.hom, N)) (i : κ) :
    genericBasis K Y hN η i =
      formTransport (genericInclusion K Y) (specGenericFibreInclusion R K) pullback.condition
        le_rfl (η i) :=
  pullbackTransportBasis_apply _ _ _ _ _ _ _ η le_rfl i

/-- Over a nonempty affine open of a flat scheme, the sections of the generic fibre form a
nontrivial ring. -/
lemma nontrivial_generic [Flat Y.hom] {π : R} (hπ : Irreducible π) {N : Y.left.Opens}
    (hN : IsAffineOpen N) {w : Y.left} (hw : w ∈ N) :
    Nontrivial Γ(genericFibre K Y, genericInclusion K Y ⁻¹ᵁ N) := by
  let := ((genericInclusion K Y).app N).hom.toAlgebra
  have := isLocalization_app K Y hπ hN
  have : Nontrivial Γ(Y.left, N) := (Y.left.presheaf.germ N w hw).hom.domain_nontrivial
  have hinj : Function.Injective
      (algebraMap Γ(Y.left, N) Γ(genericFibre K Y, genericInclusion K Y ⁻¹ᵁ N)) :=
    IsLocalization.injective _ (powers_le_nonZeroDivisors (resSec_mem_nonZeroDivisors Y hπ hN))
  exact hinj.nontrivial

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
/-- A standard smooth algebra has a finite basis of Kähler differentials. -/
lemma exists_basis_kaehler {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    [Algebra.IsStandardSmooth A B] :
    ∃ I : Type u, Finite I ∧ Nonempty (Module.Basis I B (KaehlerDifferential A B)) := by
  classical
  obtain ⟨ι, σ, hσ, hι, ⟨P⟩⟩ := (inferInstance : Algebra.IsStandardSmooth A B).out
  let := hσ
  let := hι
  exact ⟨ULift.{u} ((Set.range P.map)ᶜ : Set ι), inferInstance,
    ⟨P.basisKaehler.reindex Equiv.ulift.symm⟩⟩

/-- Around every point of a smooth scheme over `R`, there is an affine chart on which the
relative one-forms have a basis indexed by the index type of any global frame of the relative
one-forms of the generic fibre. -/
theorem exists_chart [Smooth Y.hom] {π : R} (hπ : Irreducible π) {κ : Type u}
    (E' : SheafOfModules.free (R := (genericFibre K Y).ringCatSheaf) κ ≅
      relativeDifferentials (genericHom K Y)) [Fintype κ] (w : Y.left) :
    ∃ (N : Y.left.Opens) (_ : IsAffineOpen N) (_ : w ∈ N),
      Nonempty (Module.Basis κ Γ(Y.left, N) Γ(relativeDifferentials Y.hom, N)) := by
  obtain ⟨U, hU, V, hV, hx, e, hst⟩ := Smooth.exists_isStandardSmooth Y.hom w
  let := (Y.hom.appLE U V e).hom.toAlgebra
  have : Algebra.IsStandardSmooth Γ(Spec (CommRingCat.of R), U) Γ(Y.left, V) := hst
  obtain ⟨I, -, ⟨b⟩⟩ := exists_basis_kaehler (A := Γ(Spec (CommRingCat.of R), U))
    (B := Γ(Y.left, V))
  let η := b.map (relativeDifferentialsSectionsIso Y.hom hU hV e).toLinearEquiv.symm
  have := nontrivial_generic K Y hπ hV hx
  exact ⟨V, hV, hx, ⟨η.reindex
    ((genericBasis K Y hV η).indexEquiv (globalSectionBasis E' (genericInclusion K Y ⁻¹ᵁ V)))⟩⟩

/-! ## Frame determinants -/

variable {κ : Type u} [Fintype κ] [DecidableEq κ]
  (E' : SheafOfModules.free (R := (genericFibre K Y).ringCatSheaf) κ ≅
    relativeDifferentials (genericHom K Y))

/-- The determinant of a global frame `E'` of the relative one-forms of the generic fibre with
respect to the generic transport of a basis `η` on an affine chart `N`, a unit of the sections of
the generic fibre over the preimage of `N`. -/
def frameDet {N : Y.left.Opens} (hN : IsAffineOpen N)
    (η : Module.Basis κ Γ(Y.left, N) Γ(relativeDifferentials Y.hom, N)) :
    (Γ(genericFibre K Y, genericInclusion K Y ⁻¹ᵁ N))ˣ :=
  ((genericBasis K Y hN η).isUnit_det (globalSectionBasis E' _)).unit

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
lemma coe_frameDet {N : Y.left.Opens} (hN : IsAffineOpen N)
    (η : Module.Basis κ Γ(Y.left, N) Γ(relativeDifferentials Y.hom, N)) :
    (frameDet K Y E' hN η : Γ(genericFibre K Y, genericInclusion K Y ⁻¹ᵁ N)) =
      (genericBasis K Y hN η).det (globalSectionBasis E' _) := rfl

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
/-- Restricting a frame determinant to a smaller affine chart gives the frame determinant of the
restricted basis. -/
lemma map_frameDet {N N' : Y.left.Opens} (hN : IsAffineOpen N) (hN' : IsAffineOpen N')
    (h : N' ≤ N) (η : Module.Basis κ Γ(Y.left, N) Γ(relativeDifferentials Y.hom, N)) :
    (genericFibre K Y).presheaf.map (homOfLE (Scheme.Hom.preimage_mono _ h)).op
        (frameDet K Y E' hN η : Γ(genericFibre K Y, genericInclusion K Y ⁻¹ᵁ N)) =
      (frameDet K Y E' hN' (restrictBasis Y.hom hN hN' h η) :
        Γ(genericFibre K Y, genericInclusion K Y ⁻¹ᵁ N')) := by
  have hle : genericInclusion K Y ⁻¹ᵁ N' ≤ (𝟙 (genericFibre K Y)) ⁻¹ᵁ
      (genericInclusion K Y ⁻¹ᵁ N) := Scheme.Hom.preimage_mono _ h
  let F := formTransport (𝟙 (genericFibre K Y)) (𝟙 (Spec (CommRingCat.of K)))
    (fX := genericHom K Y) (fY := genericHom K Y) (by simp) hle
  have hF : ∀ i, F (genericBasis K Y hN η i) =
      genericBasis K Y hN' (restrictBasis Y.hom hN hN' h η) i := by
    intro i
    rw [genericBasis_apply K Y hN', restrictBasis_apply, formTransport_of_restrict,
      genericBasis_apply K Y hN]
    change formTransport (𝟙 _) (𝟙 _) _ hle (formTransport _ _ _ le_rfl (η i)) = _
    rw [← formTransport_comp (𝟙 _) (genericInclusion K Y) (𝟙 _) (specGenericFibreInclusion R K)
      (by rw [Category.id_comp, Category.comp_id]) pullback.condition le_rfl hle
      (Scheme.Hom.preimage_mono _ h)]
    exact formTransport_congr (Category.id_comp _) (Category.id_comp _) _ _ _ _ _
  have hE : F ∘ (globalSectionBasis E' (genericInclusion K Y ⁻¹ᵁ N)) =
      globalSectionBasis E' (genericInclusion K Y ⁻¹ᵁ N') := by
    funext k
    change formTransport (𝟙 _) (𝟙 _) _ hle _ = _
    rw [formTransport_id]
    exact globalSectionBasis_restrict E' hle k
  have hdet := det_comp_semilinear_of_eq F (genericBasis K Y hN η)
    (genericBasis K Y hN' (restrictBasis Y.hom hN hN' h η)) hF
    (globalSectionBasis E' (genericInclusion K Y ⁻¹ᵁ N))
  rw [hE] at hdet
  rw [coe_frameDet, coe_frameDet, hdet]
  exact (appLE_id_apply hle _).symm

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
/-- **Change of chart for frame determinants**: on a common affine chart `N₃`, the frame
determinants of two charts differ by the image of a unit of `Γ(Y, N₃)`. -/
theorem frameDet_compat {N₁ N₂ N₃ : Y.left.Opens} (hN₁ : IsAffineOpen N₁)
    (hN₂ : IsAffineOpen N₂) (hN₃ : IsAffineOpen N₃) (h₁ : N₃ ≤ N₁) (h₂ : N₃ ≤ N₂)
    (η₁ : Module.Basis κ Γ(Y.left, N₁) Γ(relativeDifferentials Y.hom, N₁))
    (η₂ : Module.Basis κ Γ(Y.left, N₂) Γ(relativeDifferentials Y.hom, N₂)) :
    ∃ v : (Γ(Y.left, N₃))ˣ,
      (genericFibre K Y).presheaf.map (homOfLE (Scheme.Hom.preimage_mono _ h₁)).op
          (frameDet K Y E' hN₁ η₁ : Γ(genericFibre K Y, genericInclusion K Y ⁻¹ᵁ N₁)) =
        (genericFibre K Y).presheaf.map (homOfLE (Scheme.Hom.preimage_mono _ h₂)).op
          (frameDet K Y E' hN₂ η₂ : Γ(genericFibre K Y, genericInclusion K Y ⁻¹ᵁ N₂)) *
          (genericInclusion K Y).app N₃ (v : Γ(Y.left, N₃)) := by
  set θ₁ := restrictBasis Y.hom hN₁ hN₃ h₁ η₁
  set θ₂ := restrictBasis Y.hom hN₂ hN₃ h₂ η₂
  refine ⟨(θ₁.isUnit_det θ₂).unit, ?_⟩
  rw [map_frameDet K Y E' hN₁ hN₃ h₁, map_frameDet K Y E' hN₂ hN₃ h₂, coe_frameDet,
    coe_frameDet, IsUnit.unit_spec, ← (genericBasis K Y hN₃ θ₁).det_mul_det
      (genericBasis K Y hN₃ θ₂), mul_comm]
  congr 1
  let F := formTransport (genericInclusion K Y) (specGenericFibreInclusion R K)
    pullback.condition (le_refl (genericInclusion K Y ⁻¹ᵁ N₃))
  have hF : ∀ (θ : Module.Basis κ Γ(Y.left, N₃) Γ(relativeDifferentials Y.hom, N₃)) i,
      F (θ i) = genericBasis K Y hN₃ θ i := by
    intro θ i
    rw [genericBasis_apply K Y hN₃ θ i]
  have hdet := det_comp_semilinear_of_eq F θ₁ (genericBasis K Y hN₃ θ₁) (hF θ₁) θ₂
  have hθ : F ∘ θ₂ = genericBasis K Y hN₃ θ₂ := funext (hF θ₂)
  rw [hθ] at hdet
  rw [hdet, Scheme.Hom.app_eq_appLE]

/-- **The open part of minimal frame order**: for a smooth quasi-compact scheme `Y` over `R` with
nonempty special fibre and a global frame `E'` of the relative one-forms of its generic fibre,
there are affine charts `N w` around every point with bases `η w` of the relative one-forms
indexed like `E'`, an open `U` of `Y` and `n₀ : ℤ` such that `U` contains the generic fibre and a
point of the special fibre, and at every point `w` of the special fibre every order `n` of the
frame determinant of `η w` satisfies `n₀ ≤ n`, with `w ∈ U` iff `n = n₀`. -/
theorem exists_frame_minimal_open [Smooth Y.hom] [QuasiCompact Y.hom] {π : R}
    (hπ : Irreducible π) (hne : ∃ w : Y.left, Y.hom.base w = IsLocalRing.closedPoint R) :
    ∃ (N : Y.left → Y.left.Opens) (hN : ∀ w, IsAffineOpen (N w)) (_ : ∀ w, w ∈ N w)
      (η : ∀ w, Module.Basis κ Γ(Y.left, N w) Γ(relativeDifferentials Y.hom, N w))
      (U : Y.left.Opens) (n₀ : ℤ),
      (∀ w, Y.hom.base w ≠ IsLocalRing.closedPoint R → w ∈ U) ∧
      (∃ w ∈ U, Y.hom.base w = IsLocalRing.closedPoint R) ∧
      ∀ w, Y.hom.base w = IsLocalRing.closedPoint R → ∀ n : ℤ,
        IsOrderAt K Y hπ (frameDet K Y E' (hN w) (η w) :
          Γ(genericFibre K Y, genericInclusion K Y ⁻¹ᵁ N w)) w n →
        n₀ ≤ n ∧ (w ∈ U ↔ n = n₀) := by
  choose N hN hwN hη using exists_chart K Y hπ E'
  let η := fun w => (hη w).some
  obtain ⟨U, n₀, h₁, h₂, h₃⟩ := exists_minimal_open K Y hπ hne N hN hwN
    (fun w => frameDet K Y E' (hN w) (η w)) (by
      intro w w' x n _ hxw' hord
      obtain ⟨N', -, hxN', hN'N, -, -⟩ := id hord
      obtain ⟨N₃, hN₃, hxN₃, hN₃le⟩ :=
        exists_affine_nbhd Y (O := N w ⊓ N w') ⟨hN'N hxN', hxw'⟩
      obtain ⟨v, hv⟩ := frameDet_compat K Y E' (hN w') (hN w) hN₃
        (hN₃le.trans inf_le_right) (hN₃le.trans inf_le_left) (η w') (η w)
      exact IsOrderAt.of_eq_mul K Y hπ (hN₃le.trans inf_le_right) (hN₃le.trans inf_le_left)
        hxN₃ v hv hord)
  exact ⟨N, hN, hwN, η, U, n₀, h₁, h₂, h₃⟩

end Langlands.AlgebraicGeometry.SmoothDvrFrameCharts
