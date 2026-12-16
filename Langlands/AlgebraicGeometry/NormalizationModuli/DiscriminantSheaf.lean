import Mathlib.AlgebraicGeometry.Noetherian
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.RingTheory.Spectrum.Prime.FreeLocus
import Langlands.AnthropicFLT.Theorems.Thm_AlgebraicGeometry_Scheme_IdealSheafData_ideal_comap_of_le
import Langlands.AlgebraicGeometry.NormalizationModuli.DiscriminantIdeal
import Langlands.AlgebraicGeometry.IdealSheafGluing
import Langlands.AlgebraicGeometry.FormTransportKaehler
import Mathlib.AlgebraicGeometry.Morphisms.QuasiSeparated

/-! # Discriminant equations on affine opens -/

open CategoryTheory AlgebraicGeometry
open Langlands.AlgebraicGeometry.IdealSheafGluing

universe u

namespace Langlands.AlgebraicGeometry.NormalizationModuli

variable {X Y : Scheme.{u}}

section Gluing
set_option backward.isDefEq.respectTransparency false

variable [QuasiSeparatedSpace X]

private theorem extend_self (U : X.affineOpens) (J : Ideal Γ(X, U.1)) :
    (extend U J).ideal U = J := by
  have : IsAffine U.1 := U.2
  have hu : U.1.ι ''ᵁ U.1.ι ⁻¹ᵁ U.1 = U.1 := by
    rw [Scheme.Hom.image_preimage_eq_opensRange_inf, Scheme.Opens.opensRange_ι, inf_idem]
  have ht := U.2.preimage_of_isOpenImmersion U.1.ι (by simp)
  rw [extend, Scheme.IdealSheafData.ideal_map _ _ _ ht,
    Scheme.IdealSheafData.ofIdealTop_ideal, Ideal.map_map, ← CommRingCat.hom_comp,
    Scheme.Opens.ι_app, Scheme.Opens.topIso_inv, Scheme.Opens.toScheme_presheaf_map,
    ← Functor.map_comp]
  have hb : Function.Bijective (X.presheaf.map (homOfLE hu.le).op).hom := by
    have : homOfLE hu.le = eqToHom hu := rfl
    rw [this]
    exact ConcreteCategory.bijective_of_isIso _
  exact Ideal.comap_map_of_bijective _ hb

omit [QuasiSeparatedSpace X] in
private theorem le_ker_ideal_local {Z : Scheme.{u}} (f : Z ⟶ X) [QuasiCompact f]
    (V : X.affineOpens) (J : Ideal Γ(X, V.1))
    (h : ∀ z : Z, f z ∈ V.1 → ∃ (W : X.affineOpens) (i : W.1 ≤ V.1),
      f z ∈ W.1 ∧ J.map (X.presheaf.map (homOfLE i).op).hom ≤ f.ker.ideal W) :
    J ≤ f.ker.ideal V := by
  intro s hs
  rw [Scheme.Hom.ker_apply, RingHom.mem_ker]
  apply Z.IsSheaf.section_ext
  intro z hz
  obtain ⟨W, i, hzW, hj⟩ := h z hz
  have hzero := hj (Ideal.mem_map_of_mem _ hs)
  rw [Scheme.Hom.ker_apply, RingHom.mem_ker] at hzero
  simp only [homOfLE_leOfHom, map_zero, exists_and_left]
  refine ⟨f ⁻¹ᵁ W.1, hzW, f.preimage_mono i, ?_⟩
  rw [← RingHom.comp_apply, ← CommRingCat.hom_comp, f.naturality] at hzero
  exact hzero

/-- On a quasi-compact quasi-separated scheme, compatible ideals on any
cover by affine opens glue even if the pairwise intersections are not affine. -/
theorem glue_compatible_ideals [CompactSpace X] {ι : Type*} (U : ι → X.affineOpens)
    (hU : ∀ x : X, ∃ i, x ∈ (U i).1) (J : ∀ i, Ideal Γ(X, (U i).1))
    (hJ : ∀ i j (W : X.affineOpens) (hi : W.1 ≤ (U i).1) (hj : W.1 ≤ (U j).1),
      (J i).map (X.presheaf.map (homOfLE hi).op).hom =
        (J j).map (X.presheaf.map (homOfLE hj).op).hom) :
    ∃ I : X.IdealSheafData, ∀ i, I.ideal (U i) = J i := by
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover (fun i => (U i).1.1)
    (fun i => (U i).1.2) (fun x _ => Set.mem_iUnion.mpr (hU x))
  let I := ⨅ j : t, extend (U j) (J j)
  refine ⟨I, fun i => le_antisymm ?_ ?_⟩
  · rw [(U i).2.ideal_le_iff]
    intro x hx
    obtain ⟨j, hj, hxj⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ x))
    obtain ⟨W, hW, hxW, hw⟩ := exists_isAffineOpen_mem_and_subset
      (x := x) (U := (U i).1 ⊓ (U j).1) ⟨hx, hxj⟩
    let V : X.affineOpens := ⟨W, hW⟩
    have hi : V.1 ≤ (U i).1 := le_trans hw inf_le_left
    have hj' : V.1 ≤ (U j).1 := le_trans hw inf_le_right
    have hh : I.ideal V ≤ (J i).map (X.presheaf.map (homOfLE hi).op).hom := by
      rw [hJ i j V hi hj', ← extend_self (U j) (J j), (extend (U j) (J j)).map_ideal' (U := V) (V := U j) (homOfLE hj').op]
      exact (iInf_le (fun k : t => extend (U k) (J k)) ⟨j, hj⟩ : I ≤ _) V
    have hmap := Ideal.map_mono (f := (X.presheaf.germ V.1 x hxW).hom) hh
    rw [← I.map_ideal' (U := V) (V := U i) (homOfLE hi).op, Ideal.map_map, Ideal.map_map,
      ← CommRingCat.hom_comp, X.presheaf.germ_res] at hmap
    exact hmap
  · unfold I
    rw [Scheme.IdealSheafData.ideal_iInf, iInf_apply]
    refine le_iInf fun j => ?_
    have : IsAffine (U j).1 := (U j).2
    let L := Scheme.IdealSheafData.ofIdealTop ((J j).map (U j).1.topIso.inv.hom)
    let f := L.subschemeι ≫ (U j).1.ι
    refine le_ker_ideal_local f (U i) (J i) fun z hz => ?_
    have hzj : f z ∈ (U j).1 := (L.subschemeι z).property
    obtain ⟨W, hW, hwz, hw⟩ := exists_isAffineOpen_mem_and_subset
      (x := f z) (U := (U i).1 ⊓ (U j).1) ⟨hz, hzj⟩
    let V : X.affineOpens := ⟨W, hW⟩
    have hi : V.1 ≤ (U i).1 := le_trans hw inf_le_left
    have hj : V.1 ≤ (U j).1 := le_trans hw inf_le_right
    refine ⟨V, hi, hwz, ?_⟩
    rw [hJ i j V hi hj, ← extend_self (U j) (J j), (extend (U j) (J j)).map_ideal' (U := V) (V := U j) (homOfLE hj).op]
    exact le_rfl

end Gluing

variable {q : Y ⟶ X} {X' Y' : Scheme.{u}} {q' : Y' ⟶ X'} {a : Y' ⟶ Y} {g : X' ⟶ X}

/-- Base change on sections of an affine morphism over compatible affine opens. -/
theorem isPushout_app [IsAffineHom q] (sq : IsPullback a q' q g)
    {U : X.Opens} {V : X'.Opens} (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (i : V ≤ g ⁻¹ᵁ U) :
    ∃ j : q' ⁻¹ᵁ V ≤ a ⁻¹ᵁ q ⁻¹ᵁ U,
      IsPushout (q.app U) (g.appLE U V i) (a.appLE _ _ j) (q'.app V) := by
  have j : q' ⁻¹ᵁ V ≤ a ⁻¹ᵁ q ⁻¹ᵁ U := by
    rw [← Scheme.Hom.comp_preimage, sq.w]
    exact q'.preimage_mono i
  refine ⟨j, ?_⟩
  have h := Langlands.Scheme.isPushout_appLE_of_isPullback sq i (le_refl (q ⁻¹ᵁ U))
    (inf_eq_right.mpr j).symm hU hV (hU.preimage q)
  rw [Scheme.Hom.appLE_eq_app, Scheme.Hom.appLE_eq_app] at h
  exact h

theorem IsBasisDiscriminant.pullback [IsAffineHom q] {U : X.Opens} {V : X'.Opens}
    {d : Γ(X, U)} (hd : IsBasisDiscriminant (q.app U).hom d)
    (sq : IsPullback a q' q g) (hU : IsAffineOpen U) (hV : IsAffineOpen V) (i : V ≤ g ⁻¹ᵁ U) :
    IsBasisDiscriminant (q'.app V).hom ((g.appLE U V i).hom d) := by
  obtain ⟨_, h⟩ := isPushout_app sq hU hV i
  exact hd.pushout h

theorem IsBasisDiscriminant.restrict [IsAffineHom q] {U V : X.Opens} {d : Γ(X, U)}
    (hd : IsBasisDiscriminant (q.app U).hom d) (hU : IsAffineOpen U) (hV : IsAffineOpen V)
    (i : V ≤ U) : IsBasisDiscriminant (q.app V).hom ((X.presheaf.map (homOfLE i).op).hom d) := by
  have h := hd.pullback (IsPullback.id_horiz q) hU hV i
  exact h

/-- An ideal sheaf locally generated by determinants of trace pairings in
bases on affine opens. -/
def IsDiscriminantSheaf (q : Y ⟶ X) (I : X.IdealSheafData) : Prop :=
  ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧ ∃ d : Γ(X, U.1),
    IsBasisDiscriminant (q.app U.1).hom d ∧ I.ideal U = Ideal.span {d}

variable [IsAffineHom q] {I : X.IdealSheafData}

theorem IsDiscriminantSheaf.pullback (h : IsDiscriminantSheaf q I)
    (sq : IsPullback a q' q g) : IsDiscriminantSheaf q' (I.comap g) := by
  intro x
  obtain ⟨U, hx, d, hd, he⟩ := h (g x)
  obtain ⟨V, hV, hxV, i⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := g ⁻¹ᵁ U.1) hx
  refine ⟨⟨V, hV⟩, hxV, _, hd.pullback sq U.2 hV i, ?_⟩
  rw [I.ideal_comap_of_le g U _ i, he, Ideal.map_span, Set.image_singleton]

theorem IsDiscriminantSheaf.ideal (h : IsDiscriminantSheaf q I) (U : X.affineOpens)
    {d : Γ(X, U.1)} (hd : IsBasisDiscriminant (q.app U.1).hom d) :
    I.ideal U = Ideal.span {d} := by
  rw [U.2.ideal_ext_iff]
  intro x hx
  obtain ⟨V, hxV, e, he, hi⟩ := h x
  obtain ⟨W, hW, hxW, hw⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := U.1 ⊓ V.1) ⟨hx, hxV⟩
  have i : W ≤ U.1 := le_trans hw inf_le_left
  have j : W ≤ V.1 := le_trans hw inf_le_right
  have hw' : I.ideal ⟨W, hW⟩ = (Ideal.span {d}).map (X.presheaf.map (homOfLE i).op).hom := by
    rw [← I.map_ideal' (V := V) (homOfLE j).op, hi, Ideal.map_span, Ideal.map_span,
      Set.image_singleton, Set.image_singleton]
    exact (he.restrict V.2 hW j).span_eq (hd.restrict U.2 hW i)
  rw [← I.map_ideal' (V := U) (homOfLE i).op] at hw'
  apply_fun Ideal.map (X.presheaf.germ W x hxW).hom at hw'
  rw [Ideal.map_map, Ideal.map_map, ← CommRingCat.hom_comp, X.presheaf.germ_res] at hw'
  exact hw'

theorem IsDiscriminantSheaf.unique {I' : X.IdealSheafData} (h : IsDiscriminantSheaf q I)
    (h' : IsDiscriminantSheaf q I') : I = I' := by
  choose U hx d hd he using h
  refine Scheme.IdealSheafData.ext_of_iSup_eq_top U (eq_top_iff.mpr fun x _ => ?_) ?_
  · exact TopologicalSpace.Opens.mem_iSup.mpr ⟨x, hx x⟩
  · exact fun x => (he x).trans (h'.ideal (U x) (hd x)).symm

theorem exists_discriminantSheaf [CompactSpace X] [QuasiSeparatedSpace X]
    (h : ∀ x : X, ∃ U : X.affineOpens, x ∈ U.1 ∧ ∃ d : Γ(X, U.1),
      IsBasisDiscriminant (q.app U.1).hom d) : ∃! I, IsDiscriminantSheaf q I := by
  choose U hx d hd using h
  have hc (x y : X) (W : X.affineOpens) (i : W.1 ≤ (U x).1) (j : W.1 ≤ (U y).1) :
      (Ideal.span {d x}).map (X.presheaf.map (homOfLE i).op).hom =
        (Ideal.span {d y}).map (X.presheaf.map (homOfLE j).op).hom := by
    rw [Ideal.map_span, Ideal.map_span, Set.image_singleton, Set.image_singleton]
    exact ((hd x).restrict (U x).2 W.2 i).span_eq ((hd y).restrict (U y).2 W.2 j)
  obtain ⟨I, hI⟩ := glue_compatible_ideals U (fun x => ⟨x, hx x⟩) (fun x => Ideal.span {d x}) hc
  have hi : IsDiscriminantSheaf q I := fun x => ⟨U x, hx x, d x, hd x, hI x⟩
  exact ⟨I, hi, fun _ h' => h'.unique hi⟩

section FreeCharts

open scoped TensorProduct

attribute [local instance] RingHomInvPair.of_ringEquiv in
private lemma free_tensor_of_localizedModule {R M : Type*} [CommRing R] [AddCommGroup M]
    [Module R M] (r : R) (S : Type*) [CommRing S] [Algebra R S] [IsLocalization.Away r S]
    [Module.Free (Localization (.powers r)) (LocalizedModule.Away r M)] :
    Module.Free S (S ⊗[R] M) := by
  let T := Submonoid.powers r
  let f := TensorProduct.mk R S M 1
  let e := (IsLocalization.algEquiv T (Localization T) S).toRingEquiv
  refine Module.Free.of_equiv (R := Localization T) (M := LocalizedModule T M) (σ := e) ?_
  refine { __ := IsLocalizedModule.iso T f, map_smul' := ?_ }
  intro a x
  obtain ⟨a, s, rfl⟩ := IsLocalization.exists_mk'_eq T a
  apply ((Module.End.isUnit_iff _).mp (IsLocalizedModule.map_units f s)).1
  simp [e, ← map_smul, ← smul_assoc]

private lemma exists_basisDiscriminant_away {R B : CommRingCat.{u}} [IsNoetherianRing R]
    (f : R ⟶ B) (hfin : f.hom.Finite) (hflat : f.hom.Flat) (p : PrimeSpectrum R) :
    ∃ r ∈ p.asIdeal.primeCompl, ∀ {S C : CommRingCat.{u}} [Algebra R S] [IsLocalization.Away r S]
      {a : B ⟶ C} {b : S ⟶ C},
      IsPushout f (CommRingCat.ofHom (algebraMap R S)) a b → ∃ d : S, IsBasisDiscriminant b.hom d := by
  algebraize [f.hom]
  have : Module.FinitePresentation R B := Module.finitePresentation_of_finite R B
  have h : p ∈ Module.freeLocus R B := by rw [Module.freeLocus_eq_univ]; trivial
  have := Module.mem_freeLocus.mp h
  obtain ⟨r, hr, hfree, -⟩ := Module.FinitePresentation.exists_free_localizedModule_powers
    p.asIdeal.primeCompl (LocalizedModule.mkLinearMap p.asIdeal.primeCompl B)
    (Localization.AtPrime p.asIdeal)
  refine ⟨r, hr, ?_⟩
  intro S C _ _ a b sq
  algebraize [a.hom, b.hom, a.hom.comp f.hom]
  let : IsScalarTower R B C := IsScalarTower.of_algebraMap_eq' rfl
  let : IsScalarTower R S C := IsScalarTower.of_algebraMap_eq' (congrArg CommRingCat.Hom.hom sq.w)
  let : Algebra.IsPushout R S B C := CommRingCat.isPushout_iff_isPushout.mp sq.flip
  have := free_tensor_of_localizedModule (M := B) r S
  obtain ⟨d, hd⟩ := exists_isBasisDiscriminant S (S ⊗[R] B)
  exact ⟨d, hd.map_equiv (Algebra.IsPushout.equiv R S B C)⟩

omit [IsAffineHom q] in
/-- Finite flat maps on locally Noetherian schemes admit affine neighborhoods
with basis discriminants. -/
theorem exists_basisDiscriminant_app (q : Y ⟶ X) [IsFinite q] [Flat q] [IsLocallyNoetherian X]
    (x : X) : ∃ U : X.affineOpens, x ∈ U.1 ∧ ∃ d : Γ(X, U.1),
      IsBasisDiscriminant (q.app U.1).hom d := by
  obtain ⟨U, hU, hx, -⟩ := exists_isAffineOpen_mem_and_subset (x := x) (U := ⊤) trivial
  let : IsNoetherianRing Γ(X, U) := IsLocallyNoetherian.component_noetherian ⟨U, hU⟩
  have hflat : (q.app U).hom.Flat := by
    rw [Scheme.Hom.app_eq_appLE]
    exact q.flat_appLE hU (hU.preimage q) le_rfl
  obtain ⟨r, hr, h⟩ := exists_basisDiscriminant_away (q.app U) (q.finite_app U hU) hflat
    (hU.primeIdealOf ⟨x, hx⟩)
  refine ⟨⟨_, hU.basicOpen r⟩, ?_, ?_⟩
  · change x ∈ X.basicOpen r
    rw [← hU.fromSpec_image_basicOpen]
    exact ⟨_, hr, hU.fromSpec_primeIdealOf ⟨x, hx⟩⟩
  · have := hU.isLocalization_basicOpen r
    obtain ⟨j, hs⟩ := isPushout_app (IsPullback.id_horiz q) hU (hU.basicOpen r) (X.basicOpen_le r)
    exact h (S := Γ(X, X.basicOpen r)) hs

omit [IsAffineHom q] in
/-- The discriminant ideal sheaf of a finite flat map to a Noetherian scheme. -/
theorem exists_discriminantSheaf_of_finite_flat (q : Y ⟶ X) [IsFinite q] [Flat q]
    [AlgebraicGeometry.IsNoetherian X] : ∃! I, IsDiscriminantSheaf q I :=
  exists_discriminantSheaf (exists_basisDiscriminant_app q)

end FreeCharts

theorem IsDiscriminantSheaf.eq_top_of_etale (h : IsDiscriminantSheaf q I) [Etale q] : I = ⊤ := by
  apply h.unique
  intro x
  obtain ⟨U, hx, d, hd, -⟩ := h x
  refine ⟨U, hx, d, hd, (Ideal.span_singleton_eq_top.mpr (hd.isUnit ?_)).symm⟩
  rw [Scheme.Hom.app_eq_appLE]
  exact q.etale_appLE U.2 (U.2.preimage q) le_rfl

/-- The support of the discriminant misses every open over which the map is étale. -/
theorem IsDiscriminantSheaf.notMem_support (h : IsDiscriminantSheaf q I)
    {U : X.Opens} [Etale (q ∣_ U)] {x : X} (hx : x ∈ U) : x ∉ I.support := by
  have : IsAffineHom (q ∣_ U) := MorphismProperty.of_isPullback (P := @IsAffineHom)
    (isPullback_morphismRestrict q U).flip inferInstance
  have he := (h.pullback (isPullback_morphismRestrict q U).flip).eq_top_of_etale
  intro hm
  have hmem : (⟨x, hx⟩ : U) ∈ (I.comap U.ι).support := by
    rw [Scheme.IdealSheafData.support_comap]
    exact hm
  rw [he, Scheme.IdealSheafData.support_top] at hmem
  exact hmem

end Langlands.AlgebraicGeometry.NormalizationModuli
