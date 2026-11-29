import Langlands.CommutativeAlgebra.UniformizerUnitOrder
import Langlands.AlgebraicGeometry.DvrStableNormalization.GenericFibre
import Langlands.AlgebraicGeometry.SmoothDvrGlobalSections
import Langlands.AnthropicFLT.Definitions.Def_AlgebraicGeometry_NeronModelPropertyBundleCarrier

/-! # Orders of units on the generic fibre of a smooth scheme over a discrete valuation ring -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite NeronModelInfra

namespace Langlands.AlgebraicGeometry.SmoothDvrUnitOrder

open Langlands.AlgebraicGeometry.DvrStableNormalization
open Langlands.CommutativeAlgebra.UniformizerUnitOrder
open Langlands.GroupScheme.IntegralModel.Smoothening

variable {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  (K : Type u) [Field K] [Algebra R K] [IsFractionRing R K]
  (Y : Over (Spec (CommRingCat.of R)))

instance isOpenImmersion_specGenericFibreInclusion :
    IsOpenImmersion (specGenericFibreInclusion R K) :=
  isOpenImmersion_spec_fractionRing_of_dvr R K

/-- The generic fibre `Y ×_R K` of a scheme over `Spec R`. -/
abbrev genericFibre : Scheme.{u} := pullback Y.hom (specGenericFibreInclusion R K)

/-- The inclusion of the generic fibre, an open immersion. -/
abbrev genericInclusion : genericFibre K Y ⟶ Y.left :=
  pullback.fst Y.hom (specGenericFibreInclusion R K)

set_option backward.isDefEq.respectTransparency.types false in
theorem opensRange_specGenericFibreInclusion {π : R} (hπ : Irreducible π) :
    (specGenericFibreInclusion R K).opensRange =
      (Spec (CommRingCat.of R)).basicOpen (sec R π) := by
  have := isLocalizationAway_fractionRing_of_dvr R K hπ
  refine Eq.trans ?_ (basicOpen_eq_of_affine (R := CommRingCat.of R) π).symm
  exact TopologicalSpace.Opens.ext (PrimeSpectrum.localization_away_comap_range K π)

/-- The generic fibre is the basic open of the uniformizer. -/
theorem opensRange_genericInclusion {π : R} (hπ : Irreducible π) :
    (genericInclusion K Y).opensRange = Y.left.basicOpen (pullSec Y π) := by
  rw [Scheme.Hom.opensRange_pullbackFst, opensRange_specGenericFibreInclusion K hπ,
    Scheme.preimage_basicOpen_top]

/-- A point lies in the basic open of the uniformizer iff it is not on the special fibre. -/
theorem mem_basicOpen_pullSec_iff {π : R} (hπ : Irreducible π) (x : Y.left) :
    x ∈ Y.left.basicOpen (pullSec Y π) ↔ Y.hom x ≠ IsLocalRing.closedPoint R :=
  SmoothDvrGlobalSections.mem_basicOpen_scalar_iff Y hπ x

/-- Over an affine open `N`, the sections of the generic fibre over the preimage of `N` are the
localization of `Γ(Y, N)` away from the uniformizer. -/
theorem isLocalization_app {π : R} (hπ : Irreducible π) {N : Y.left.Opens}
    (hN : IsAffineOpen N) :
    letI := ((genericInclusion K Y).app N).hom.toAlgebra
    IsLocalization.Away (resSec Y π N) Γ(genericFibre K Y, genericInclusion K Y ⁻¹ᵁ N) :=
  isLocalization_app_of_opensRange_eq (genericInclusion K Y) (pullSec Y π)
    (opensRange_genericInclusion K Y hπ) hN

/-- The uniformizer as a section of the generic fibre over the preimage of `N`. -/
abbrev genPi (π : R) (N : Y.left.Opens) : Γ(genericFibre K Y, genericInclusion K Y ⁻¹ᵁ N) :=
  (genericInclusion K Y).app N (resSec Y π N)

omit [IsDomain R] [IsDiscreteValuationRing R] in
lemma resSec_map (π : R) {N N' : Y.left.Opens} (h : N' ≤ N) :
    Y.left.presheaf.map (homOfLE h).op (resSec Y π N) = resSec Y π N' := by
  simp only [resSec, ← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
lemma map_app {N N' : Y.left.Opens} (h : N' ≤ N) (a : Γ(Y.left, N)) :
    (genericFibre K Y).presheaf.map (homOfLE (Scheme.Hom.preimage_mono _ h)).op
        ((genericInclusion K Y).app N a) =
      (genericInclusion K Y).app N' (Y.left.presheaf.map (homOfLE h).op a) := by
  rw [← CommRingCat.comp_apply, ← CommRingCat.comp_apply, Scheme.Hom.naturality]
  rfl

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
lemma map_genPi (π : R) {N N' : Y.left.Opens} (h : N' ≤ N) :
    (genericFibre K Y).presheaf.map (homOfLE (Scheme.Hom.preimage_mono _ h)).op
        (genPi K Y π N) = genPi K Y π N' := by
  rw [map_app K Y h, resSec_map Y π h]

lemma isUnit_genPi {π : R} (hπ : Irreducible π) (N : Y.left.Opens) :
    IsUnit (genPi K Y π N) := by
  set X := genericFibre K Y
  set j := genericInclusion K Y
  set f := j.appTop (pullSec Y π)
  have hB : X.basicOpen f = ⊤ := by
    rw [← Scheme.preimage_basicOpen_top, ← opensRange_genericInclusion K Y hπ]
    exact top_unique fun x _ => ⟨x, rfl⟩
  have h1 : IsUnit (X.presheaf.map (homOfLE (X.basicOpen_le f)).op f) :=
    RingedSpace.isUnit_res_basicOpen X.toRingedSpace f
  have h2 : j ⁻¹ᵁ N ≤ X.basicOpen f := by rw [hB]; exact le_top
  have h3 := h1.map (X.presheaf.map (homOfLE h2).op).hom
  have h0 : resSec Y π ⊤ = pullSec Y π := by
    rw [resSec, show (homOfLE le_top : (⊤ : Y.left.Opens) ⟶ ⊤) = 𝟙 _ from rfl, op_id,
      CategoryTheory.Functor.map_id]
    rfl
  have h4 : genPi K Y π N = X.presheaf.map (homOfLE (Scheme.Hom.preimage_mono _ le_top)).op f := by
    rw [← map_genPi K Y π (le_top : N ≤ ⊤), genPi, h0]
    rfl
  rw [h4]
  convert h3 using 1
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

/-- The uniformizer as a unit of the sections of the generic fibre over the preimage of `N`. -/
abbrev genPiUnit {π : R} (hπ : Irreducible π) (N : Y.left.Opens) :
    (Γ(genericFibre K Y, genericInclusion K Y ⁻¹ᵁ N))ˣ :=
  (isUnit_genPi K Y hπ N).unit

lemma map_genPiUnit {π : R} (hπ : Irreducible π) {N N' : Y.left.Opens} (h : N' ≤ N) :
    Units.map ((genericFibre K Y).presheaf.map
        (homOfLE (Scheme.Hom.preimage_mono _ h)).op).hom.toMonoidHom (genPiUnit K Y hπ N) =
      genPiUnit K Y hπ N' :=
  Units.ext (map_genPi K Y π h)

/-- On the special fibre, the uniformizer is not invertible on any open neighbourhood. -/
lemma not_isUnit_resSec {π : R} (hπ : Irreducible π) {N : Y.left.Opens} {w : Y.left}
    (hw : w ∈ N) (hs : Y.hom w = IsLocalRing.closedPoint R) : ¬ IsUnit (resSec Y π N) := by
  intro hu
  have h := Y.left.basicOpen_of_isUnit hu
  rw [resSec, Scheme.basicOpen_res] at h
  have hw' : w ∈ Y.left.basicOpen (pullSec Y π) := by
    rw [← h] at hw; exact hw.2
  exact (mem_basicOpen_pullSec_iff Y hπ w).mp hw' hs

omit [IsDomain R] [IsDiscreteValuationRing R] in
/-- A section `f` lies in the prime ideal of a point `w` of an affine open iff `w` is not in the
basic open of `f`. -/
lemma mem_primeIdealOf_iff {N : Y.left.Opens} (hN : IsAffineOpen N) {w : Y.left} (hw : w ∈ N)
    (f : Γ(Y.left, N)) :
    f ∈ (hN.primeIdealOf ⟨w, hw⟩).asIdeal ↔ w ∉ Y.left.basicOpen f := by
  let := Y.left.presheaf.algebra_section_stalk ⟨w, hw⟩
  have := hN.isLocalization_stalk ⟨w, hw⟩
  rw [Scheme.mem_basicOpen _ _ _ hw]
  have h := IsLocalization.AtPrime.isUnit_to_map_iff (Y.left.presheaf.stalk w)
    (hN.primeIdealOf ⟨w, hw⟩).asIdeal f
  change IsUnit (algebraMap _ _ f) ↔ _ at h
  rw [show (algebraMap Γ(Y.left, N) (Y.left.presheaf.stalk w) f) =
    Y.left.presheaf.germ N w hw f from rfl] at h
  rw [h]
  simp [Ideal.primeCompl]

/-! ## The order of a unit at a point of the special fibre -/

/-- `IsOrderAt c w n`: on some affine open neighbourhood `N'` of `w` inside `N`, the section `c`
of the generic fibre is `π ^ n` times the restriction of a unit of `Γ(Y, N')`. -/
def IsOrderAt {π : R} (hπ : Irreducible π) {N : Y.left.Opens}
    (c : Γ(genericFibre K Y, genericInclusion K Y ⁻¹ᵁ N)) (w : Y.left) (n : ℤ) : Prop :=
  ∃ (N' : Y.left.Opens) (_ : IsAffineOpen N') (_ : w ∈ N') (h : N' ≤ N) (u : (Γ(Y.left, N'))ˣ),
    (genericFibre K Y).presheaf.map (homOfLE (Scheme.Hom.preimage_mono _ h)).op c =
      ((genPiUnit K Y hπ N' ^ n : (Γ(genericFibre K Y, genericInclusion K Y ⁻¹ᵁ N'))ˣ) :
        Γ(genericFibre K Y, genericInclusion K Y ⁻¹ᵁ N')) *
        (genericInclusion K Y).app N' (u : Γ(Y.left, N'))

omit [IsDomain R] [IsDiscreteValuationRing R] in
lemma exists_affine_nbhd {O : Y.left.Opens} {w : Y.left} (hw : w ∈ O) :
    ∃ N : Y.left.Opens, IsAffineOpen N ∧ w ∈ N ∧ N ≤ O := by
  obtain ⟨_, ⟨V, hV, rfl⟩, hxV, hVU⟩ :=
    Y.left.isBasis_affineOpens.exists_subset_of_mem_open hw O.2
  exact ⟨V, hV, hxV, hVU⟩

omit [IsDomain R] [IsDiscreteValuationRing R] [IsFractionRing R K] in
lemma map_map_apply {U V W : (genericFibre K Y).Opens} (a : W ≤ V) (b : V ≤ U)
    (c : Γ(genericFibre K Y, U)) :
    (genericFibre K Y).presheaf.map (homOfLE a).op ((genericFibre K Y).presheaf.map
      (homOfLE b).op c) = (genericFibre K Y).presheaf.map (homOfLE (a.trans b)).op c := by
  rw [← CommRingCat.comp_apply, ← Functor.map_comp]
  rfl

lemma map_genPiUnit_zpow {π : R} (hπ : Irreducible π) {N N' : Y.left.Opens} (h : N' ≤ N)
    (n : ℤ) :
    (genericFibre K Y).presheaf.map (homOfLE (Scheme.Hom.preimage_mono _ h)).op
        ((genPiUnit K Y hπ N ^ n : (Γ(genericFibre K Y, genericInclusion K Y ⁻¹ᵁ N))ˣ) :
          Γ(genericFibre K Y, genericInclusion K Y ⁻¹ᵁ N)) =
      ((genPiUnit K Y hπ N' ^ n : (Γ(genericFibre K Y, genericInclusion K Y ⁻¹ᵁ N'))ˣ) :
          Γ(genericFibre K Y, genericInclusion K Y ⁻¹ᵁ N')) := by
  rw [← map_genPiUnit K Y hπ h, ← map_zpow]
  rfl

/-- Restricting an order equation to a smaller open. -/
lemma map_order_eq {π : R} (hπ : Irreducible π) {N N' N'' : Y.left.Opens} (h' : N' ≤ N)
    (h'' : N'' ≤ N') (c : Γ(genericFibre K Y, genericInclusion K Y ⁻¹ᵁ N)) (n : ℤ)
    (u : Γ(Y.left, N'))
    (hc : (genericFibre K Y).presheaf.map (homOfLE (Scheme.Hom.preimage_mono _ h')).op c =
      ((genPiUnit K Y hπ N' ^ n : (Γ(genericFibre K Y, genericInclusion K Y ⁻¹ᵁ N'))ˣ) :
        Γ(genericFibre K Y, genericInclusion K Y ⁻¹ᵁ N')) * (genericInclusion K Y).app N' u) :
    (genericFibre K Y).presheaf.map
        (homOfLE (Scheme.Hom.preimage_mono _ (h''.trans h'))).op c =
      ((genPiUnit K Y hπ N'' ^ n : (Γ(genericFibre K Y, genericInclusion K Y ⁻¹ᵁ N''))ˣ) :
        Γ(genericFibre K Y, genericInclusion K Y ⁻¹ᵁ N'')) *
        (genericInclusion K Y).app N'' (Y.left.presheaf.map (homOfLE h'').op u) := by
  have := congrArg ((genericFibre K Y).presheaf.map
    (homOfLE (Scheme.Hom.preimage_mono (genericInclusion K Y) h'')).op) hc
  rw [map_map_apply, map_mul, map_genPiUnit_zpow K Y hπ h'', map_app K Y h''] at this
  exact this

/-- Uniqueness of the exponent on an affine open meeting the special fibre. -/
lemma zpow_eq_of_mul_eq [Flat Y.hom] {π : R} (hπ : Irreducible π) {N : Y.left.Opens}
    (hN : IsAffineOpen N) {w : Y.left} (hw : w ∈ N) (hs : Y.hom w = IsLocalRing.closedPoint R)
    {n m : ℤ} {u v : (Γ(Y.left, N))ˣ}
    (h : ((genPiUnit K Y hπ N ^ n : (Γ(genericFibre K Y, genericInclusion K Y ⁻¹ᵁ N))ˣ) :
        Γ(genericFibre K Y, genericInclusion K Y ⁻¹ᵁ N)) *
          (genericInclusion K Y).app N (u : Γ(Y.left, N)) =
        ((genPiUnit K Y hπ N ^ m : (Γ(genericFibre K Y, genericInclusion K Y ⁻¹ᵁ N))ˣ) :
          Γ(genericFibre K Y, genericInclusion K Y ⁻¹ᵁ N)) *
          (genericInclusion K Y).app N (v : Γ(Y.left, N))) : n = m := by
  let := ((genericInclusion K Y).app N).hom.toAlgebra
  have := isLocalization_app K Y hπ hN
  have hU : awayUnit Γ(genericFibre K Y, genericInclusion K Y ⁻¹ᵁ N) (resSec Y π N) =
      genPiUnit K Y hπ N := Units.ext rfl
  refine zpow_injective (L := Γ(genericFibre K Y, genericInclusion K Y ⁻¹ᵁ N)) (resSec Y π N)
    (resSec_mem_nonZeroDivisors Y hπ hN) (not_isUnit_resSec Y hπ hw hs) (u := u) (v := v) ?_
  rw [hU]
  exact h

/-- **Uniqueness of the order** at a point of the special fibre. -/
theorem isOrderAt_unique [Flat Y.hom] {π : R} (hπ : Irreducible π) {N : Y.left.Opens}
    {c : Γ(genericFibre K Y, genericInclusion K Y ⁻¹ᵁ N)} {w : Y.left}
    (hs : Y.hom w = IsLocalRing.closedPoint R) {n m : ℤ}
    (hn : IsOrderAt K Y hπ c w n) (hm : IsOrderAt K Y hπ c w m) : n = m := by
  obtain ⟨N₁, -, hw₁, h₁, u₁, e₁⟩ := hn
  obtain ⟨N₂, -, hw₂, h₂, u₂, e₂⟩ := hm
  obtain ⟨N₃, hN₃, hw₃, h₃⟩ := exists_affine_nbhd Y (O := N₁ ⊓ N₂) ⟨hw₁, hw₂⟩
  have e₁' := map_order_eq K Y hπ h₁ (h₃.trans inf_le_left) c n u₁ e₁
  have e₂' := map_order_eq K Y hπ h₂ (h₃.trans inf_le_right) c m u₂ e₂
  exact zpow_eq_of_mul_eq K Y hπ hN₃ hw₃ hs
    (u := Units.map (Y.left.presheaf.map (homOfLE (h₃.trans inf_le_left)).op).hom.toMonoidHom u₁)
    (v := Units.map (Y.left.presheaf.map (homOfLE (h₃.trans inf_le_right)).op).hom.toMonoidHom u₂)
    (e₁'.symm.trans e₂')

/-- **Local constancy of the order**: the witness of an order at `w` is a witness at every point
of a neighbourhood of `w`. -/
theorem IsOrderAt.exists_nhds {π : R} (hπ : Irreducible π) {N : Y.left.Opens}
    {c : Γ(genericFibre K Y, genericInclusion K Y ⁻¹ᵁ N)} {w : Y.left} {n : ℤ}
    (h : IsOrderAt K Y hπ c w n) :
    ∃ O : Y.left.Opens, w ∈ O ∧ ∀ w' ∈ O, IsOrderAt K Y hπ c w' n := by
  obtain ⟨N', hN', hw', h', u, e⟩ := h
  exact ⟨N', hw', fun w' hw'' => ⟨N', hN', hw'', h', u, e⟩⟩

/-- **Change of chart**: sections that agree up to a unit of `Γ(Y, N₃)` on an open
neighbourhood `N₃` of `w` have the same order at `w`. -/
theorem IsOrderAt.of_eq_mul {π : R} (hπ : Irreducible π) {N₁ N₂ N₃ : Y.left.Opens}
    (h₁ : N₃ ≤ N₁) (h₂ : N₃ ≤ N₂) {c₁ : Γ(genericFibre K Y, genericInclusion K Y ⁻¹ᵁ N₁)}
    {c₂ : Γ(genericFibre K Y, genericInclusion K Y ⁻¹ᵁ N₂)} {w : Y.left} (hw : w ∈ N₃)
    (v : (Γ(Y.left, N₃))ˣ)
    (hc : (genericFibre K Y).presheaf.map (homOfLE (Scheme.Hom.preimage_mono _ h₁)).op c₁ =
      (genericFibre K Y).presheaf.map (homOfLE (Scheme.Hom.preimage_mono _ h₂)).op c₂ *
        (genericInclusion K Y).app N₃ (v : Γ(Y.left, N₃)))
    {n : ℤ} (h : IsOrderAt K Y hπ c₂ w n) : IsOrderAt K Y hπ c₁ w n := by
  obtain ⟨N', -, hw', h', u, e⟩ := h
  obtain ⟨N'', hN'', hw'', h''⟩ := exists_affine_nbhd Y (O := N' ⊓ N₃) ⟨hw', hw⟩
  have e' := map_order_eq K Y hπ h' (h''.trans inf_le_left) c₂ n u e
  have hc' := congrArg ((genericFibre K Y).presheaf.map
    (homOfLE (Scheme.Hom.preimage_mono (genericInclusion K Y) (h''.trans inf_le_right))).op) hc
  rw [map_map_apply, map_mul, map_map_apply, map_app K Y (h''.trans inf_le_right)] at hc'
  refine ⟨N'', hN'', hw'', (h''.trans inf_le_right).trans h₁,
    Units.map (Y.left.presheaf.map (homOfLE (h''.trans inf_le_left)).op).hom.toMonoidHom u *
      Units.map (Y.left.presheaf.map (homOfLE (h''.trans inf_le_right)).op).hom.toMonoidHom v,
    ?_⟩
  rw [hc', e', Units.val_mul, map_mul, mul_assoc]
  rfl

/-- **Existence of the order** of a unit of the generic fibre at a point of the special fibre. -/
theorem exists_isOrderAt [Smooth Y.hom] {π : R} (hπ : Irreducible π) {N : Y.left.Opens}
    (hN : IsAffineOpen N) (c : (Γ(genericFibre K Y, genericInclusion K Y ⁻¹ᵁ N))ˣ)
    {w : Y.left} (hw : w ∈ N) (hs : Y.hom w = IsLocalRing.closedPoint R) :
    ∃ n : ℤ, IsOrderAt K Y hπ (c : Γ(genericFibre K Y, genericInclusion K Y ⁻¹ᵁ N)) w n := by
  let := openAlgebra Y N
  have := smooth_openAlgebra Y ⟨N, hN⟩
  let := ((genericInclusion K Y).app N).hom.toAlgebra
  have := isLocalization_app K Y hπ hN
  let := Y.left.presheaf.algebra_section_stalk ⟨w, hw⟩
  have := hN.isLocalization_stalk ⟨w, hw⟩
  set P := (hN.primeIdealOf ⟨w, hw⟩).asIdeal with hP
  have hres : algebraMap R Γ(Y.left, N) π = resSec Y π N := rfl
  have hπP : algebraMap R Γ(Y.left, N) π ∈ P := by
    rw [hP, mem_primeIdealOf_iff Y hN hw, hres, resSec, Scheme.basicOpen_res]
    rintro ⟨-, hb⟩
    exact (mem_basicOpen_pullSec_iff Y hπ w).mp hb hs
  obtain ⟨hdom, hprime⟩ := isDomain_and_prime_of_smooth hπ P hπP (Y.left.presheaf.stalk w)
  rw [hres] at hprime
  obtain ⟨n, s, t, hsP, htP, e⟩ := exists_zpow_mul (L := Γ(genericFibre K Y,
    genericInclusion K Y ⁻¹ᵁ N)) (resSec Y π N) (resSec_mem_nonZeroDivisors Y hπ hN) P hprime c
  rw [hP, mem_primeIdealOf_iff Y hN hw, not_not] at hsP htP
  set N' := Y.left.basicOpen (s * t) with hN'
  have hN'N : N' ≤ N := Y.left.basicOpen_le _
  have hwN' : w ∈ N' := by rw [hN', Scheme.basicOpen_mul]; exact ⟨hsP, htP⟩
  have hst : IsUnit (Y.left.presheaf.map (homOfLE hN'N).op (s * t)) :=
    RingedSpace.isUnit_res_basicOpen Y.left.toRingedSpace (s * t)
  rw [map_mul] at hst
  have hs' := isUnit_of_mul_isUnit_left hst
  have ht' := isUnit_of_mul_isUnit_right hst
  refine ⟨n, N', hN.basicOpen _, hwN', hN'N, hs'.unit * ht'.unit⁻¹, ?_⟩
  -- restrict the equation `t * c = s * π ^ n` to the preimage of `N'`
  have e' := congrArg ((genericFibre K Y).presheaf.map
    (homOfLE (Scheme.Hom.preimage_mono (genericInclusion K Y) hN'N)).op) e
  have hU : awayUnit Γ(genericFibre K Y, genericInclusion K Y ⁻¹ᵁ N) (resSec Y π N) =
      genPiUnit K Y hπ N := Units.ext rfl
  rw [hU, map_mul, map_mul, map_genPiUnit_zpow K Y hπ hN'N] at e'
  change (genericFibre K Y).presheaf.map _ ((genericInclusion K Y).app N t) * _ =
    (genericFibre K Y).presheaf.map _ ((genericInclusion K Y).app N s) * _ at e'
  rw [map_app K Y hN'N, map_app K Y hN'N] at e'
  have htu := ht'.map ((genericInclusion K Y).app N').hom
  refine htu.mul_left_cancel ?_
  rw [e', Units.val_mul, IsUnit.unit_spec, map_mul]
  set j' := ((genericInclusion K Y).app N').hom
  have hinv : j' (Y.left.presheaf.map (homOfLE hN'N).op t) * j' ((ht'.unit⁻¹ : _ˣ) : _) = 1 := by
    rw [← map_mul, IsUnit.mul_val_inv, map_one]
  linear_combination (-(j' (Y.left.presheaf.map (homOfLE hN'N).op s) *
    ((genPiUnit K Y hπ N' ^ n : _ˣ) : Γ(genericFibre K Y, genericInclusion K Y ⁻¹ᵁ N')))) * hinv

/-! ## The minimum of a locally constant function on a compact closed set -/

/-- A function `f : X → ℤ` that is locally constant along a nonempty closed subset `F` of a
compact space attains a minimum `n₀` on `F`, and the set of points outside `F` or of value `n₀` is
open. -/
theorem exists_min_isOpen {X : Type*} [TopologicalSpace X] [CompactSpace X] {F : Set X}
    (hF : IsClosed F) (hne : F.Nonempty) (f : X → ℤ)
    (hf : ∀ x ∈ F, ∃ O : Set X, IsOpen O ∧ x ∈ O ∧ ∀ y ∈ O, y ∈ F → f y = f x) :
    ∃ n₀ : ℤ, (∀ x ∈ F, n₀ ≤ f x) ∧ (∃ x ∈ F, f x = n₀) ∧ IsOpen {x | x ∈ F → f x = n₀} := by
  have hcont : ContinuousOn f F := by
    intro x hx
    obtain ⟨O, hO, hxO, hfO⟩ := hf x hx
    have hev : (fun _ => f x) =ᶠ[nhdsWithin x F] f := by
      filter_upwards [inter_mem_nhdsWithin F (hO.mem_nhds hxO)] with y hy
      exact (hfO y hy.2 hy.1).symm
    exact (tendsto_const_nhds (x := f x)).congr' hev
  obtain ⟨x₀, hx₀, hmin⟩ := hF.isCompact.exists_isMinOn hne hcont
  refine ⟨f x₀, fun x hx => hmin hx, ⟨x₀, hx₀, rfl⟩, ?_⟩
  rw [isOpen_iff_forall_mem_open]
  intro x hx
  by_cases hxF : x ∈ F
  · obtain ⟨O, hO, hxO, hfO⟩ := hf x hxF
    exact ⟨O, fun y hy hyF => (hfO y hy hyF).trans (hx hxF), hO, hxO⟩
  · exact ⟨Fᶜ, fun y hy hyF => absurd hyF hy, hF.isOpen_compl, hxF⟩

/-! ## The open part of minimal order -/

/-- Let `Y` be a smooth quasi-compact scheme over `R` with nonempty special fibre. Given at every
point `w` an affine open neighbourhood `N w` and a unit `c w` of the generic fibre over it, such
that the orders of the `c w` at points of the special fibre do not depend on the chart, there is
an open `U` containing the generic fibre and meeting the special fibre, and an integer `n₀`, such
that the order of `c w` at every point `w` of the special fibre is at least `n₀`, with equality
exactly when `w ∈ U`. -/
theorem exists_minimal_open [Smooth Y.hom] [QuasiCompact Y.hom] {π : R} (hπ : Irreducible π)
    (hne : ∃ w : Y.left, Y.hom.base w = IsLocalRing.closedPoint R)
    (N : Y.left → Y.left.Opens) (hN : ∀ w, IsAffineOpen (N w)) (hwN : ∀ w, w ∈ N w)
    (c : ∀ w, (Γ(genericFibre K Y, genericInclusion K Y ⁻¹ᵁ N w))ˣ)
    (hcompat : ∀ w w' x n, Y.hom.base x = IsLocalRing.closedPoint R → x ∈ N w' →
      IsOrderAt K Y hπ (c w : Γ(genericFibre K Y, genericInclusion K Y ⁻¹ᵁ N w)) x n →
      IsOrderAt K Y hπ (c w' : Γ(genericFibre K Y, genericInclusion K Y ⁻¹ᵁ N w')) x n) :
    ∃ (U : Y.left.Opens) (n₀ : ℤ),
      (∀ w, Y.hom.base w ≠ IsLocalRing.closedPoint R → w ∈ U) ∧
      (∃ w ∈ U, Y.hom.base w = IsLocalRing.closedPoint R) ∧
      ∀ w, Y.hom.base w = IsLocalRing.closedPoint R → ∀ n : ℤ,
        IsOrderAt K Y hπ (c w : Γ(genericFibre K Y, genericInclusion K Y ⁻¹ᵁ N w)) w n →
        n₀ ≤ n ∧ (w ∈ U ↔ n = n₀) := by
  classical
  have : CompactSpace Y.left := QuasiCompact.compactSpace_of_compactSpace Y.hom
  set F : Set Y.left := {w | Y.hom.base w = IsLocalRing.closedPoint R} with hFdef
  have hF : IsClosed F := by
    have : F = (Y.left.basicOpen (pullSec Y π) : Set Y.left)ᶜ := by
      ext w
      simp only [hFdef, Set.mem_ofPred_eq, Set.mem_compl_iff, SetLike.mem_coe,
        mem_basicOpen_pullSec_iff Y hπ w, not_not]
    rw [this]
    exact (Y.left.basicOpen (pullSec Y π)).2.isClosed_compl
  have hex : ∀ w ∈ F, ∃ n : ℤ, IsOrderAt K Y hπ
      (c w : Γ(genericFibre K Y, genericInclusion K Y ⁻¹ᵁ N w)) w n :=
    fun w hw => exists_isOrderAt K Y hπ (hN w) (c w) (hwN w) hw
  let ord : Y.left → ℤ := fun w => if hw : w ∈ F then (hex w hw).choose else 0
  have hord : ∀ w (hw : w ∈ F), IsOrderAt K Y hπ
      (c w : Γ(genericFibre K Y, genericInclusion K Y ⁻¹ᵁ N w)) w (ord w) := by
    intro w hw
    simp only [ord, hw, ↓reduceDIte]
    exact (hex w hw).choose_spec
  have hord_eq : ∀ w (hw : w ∈ F) n, IsOrderAt K Y hπ
      (c w : Γ(genericFibre K Y, genericInclusion K Y ⁻¹ᵁ N w)) w n → n = ord w :=
    fun w hw n hn => isOrderAt_unique K Y hπ hw hn (hord w hw)
  have hloc : ∀ x ∈ F, ∃ O : Set Y.left, IsOpen O ∧ x ∈ O ∧ ∀ y ∈ O, y ∈ F → ord y = ord x := by
    intro x hx
    obtain ⟨O, hxO, hO⟩ := (hord x hx).exists_nhds
    refine ⟨O, O.2, hxO, fun y hy hyF => ?_⟩
    exact (hord_eq y hyF _ (hcompat x y y _ hyF (hwN y) (hO y hy))).symm
  obtain ⟨n₀, hmin, ⟨x₀, hx₀, hx₀n⟩, hopen⟩ := exists_min_isOpen hF hne ord hloc
  refine ⟨⟨_, hopen⟩, n₀, fun w hw hwF => absurd hwF hw, ⟨x₀, fun _ => hx₀n, hx₀⟩, ?_⟩
  intro w hw n hn
  rw [hord_eq w hw n hn]
  exact ⟨hmin w hw, ⟨fun h => h hw, fun h _ => h⟩⟩

end Langlands.AlgebraicGeometry.SmoothDvrUnitOrder
