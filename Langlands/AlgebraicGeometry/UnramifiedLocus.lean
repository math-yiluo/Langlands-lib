import Mathlib.RingTheory.Unramified.Locus
import Mathlib.RingTheory.LocalRing.Module
import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
import Mathlib.RingTheory.Kaehler.TensorProduct
import Mathlib.AlgebraicGeometry.Morphisms.FormallyUnramified
import Mathlib.AlgebraicGeometry.Morphisms.FiniteType
import Mathlib.AlgebraicGeometry.PullbackCarrier

/-! # The unramified locus and base change -/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open TensorProduct CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.AlgebraicGeometry.UnramifiedLocus

/-- For a finite module, the support of a base change is the inverse image of the support. -/
theorem mem_support_baseChange_iff {B B' M : Type*} [CommRing B] [CommRing B'] [Algebra B B']
    [AddCommGroup M] [Module B M] [Module.Finite B M] (q : PrimeSpectrum B') :
    q ∈ Module.support B' (B' ⊗[B] M) ↔
      PrimeSpectrum.comap (algebraMap B B') q ∈ Module.support B M := by
  let p := PrimeSpectrum.comap (algebraMap B B') q
  let κq := q.asIdeal.ResidueField
  let κp := p.asIdeal.ResidueField
  rw [Module.mem_support_iff_nontrivial_residueField_tensorProduct,
    Module.mem_support_iff_nontrivial_residueField_tensorProduct]
  let e₁ := AlgebraTensorModule.cancelBaseChange B B' κq κq M
  rw [e₁.nontrivial_congr]
  let : Algebra κp κq :=
    (Ideal.ResidueField.map p.asIdeal q.asIdeal (algebraMap B B') rfl).toAlgebra
  have : IsScalarTower B κp κq := IsScalarTower.of_algebraMap_eq (fun b ↦ by
    have h := Ideal.ResidueField.map_algebraMap p.asIdeal q.asIdeal (algebraMap B B') rfl b
    rw [IsScalarTower.algebraMap_apply B B' κq b]
    exact h.symm)
  let e₂ := AlgebraTensorModule.cancelBaseChange B κp κq κq M
  rw [← e₂.nontrivial_congr]
  exact Module.FaithfullyFlat.nontrivial_tensorProduct_iff_right κp κq

/-- The unramified locus of a finite-type algebra is compatible with any base change. -/
theorem mem_unramifiedLocus_baseChange_iff {A A' B B' : Type*} [CommRing A] [CommRing A']
    [CommRing B] [CommRing B'] [Algebra A A'] [Algebra A B] [Algebra A' B'] [Algebra B B']
    [Algebra A B'] [IsScalarTower A A' B'] [IsScalarTower A B B'] [Algebra.IsPushout A A' B B']
    [Algebra.FiniteType A B] (q : PrimeSpectrum B') :
    q ∈ Algebra.unramifiedLocus A' B' ↔
      PrimeSpectrum.comap (algebraMap B B') q ∈ Algebra.unramifiedLocus A B := by
  rw [Algebra.unramifiedLocus_eq_compl_support, Algebra.unramifiedLocus_eq_compl_support,
    Set.mem_compl_iff, Set.mem_compl_iff, not_iff_not,
    ← (KaehlerDifferential.tensorKaehlerEquiv A A' B B').support_eq]
  exact mem_support_baseChange_iff q

section Scheme

variable {X Y : Scheme.{u}}

/-- The unramified locus of a morphism of schemes: the union of the opens of the source on
which the morphism is formally unramified. -/
def unramifiedLocus (f : X ⟶ Y) : X.Opens :=
  sSup {W : X.Opens | FormallyUnramified (W.ι ≫ f)}

theorem mem_unramifiedLocus_iff (f : X ⟶ Y) (x : X) :
    x ∈ unramifiedLocus f ↔ ∃ W : X.Opens, x ∈ W ∧ FormallyUnramified (W.ι ≫ f) := by
  simp only [unramifiedLocus, TopologicalSpace.Opens.mem_sSup, Set.mem_ofPred_eq]
  exact ⟨fun ⟨W, hW, hx⟩ ↦ ⟨W, hx, hW⟩, fun ⟨W, hx, hW⟩ ↦ ⟨W, hW, hx⟩⟩

theorem le_unramifiedLocus (f : X ⟶ Y) {W : X.Opens} (hW : FormallyUnramified (W.ι ≫ f)) :
    W ≤ unramifiedLocus f :=
  le_sSup hW

instance formallyUnramified_unramifiedLocus (f : X ⟶ Y) :
    FormallyUnramified ((unramifiedLocus f).ι ≫ f) := by
  let N := unramifiedLocus f
  refine IsZariskiLocalAtSource.of_iSup_eq_top (P := @FormallyUnramified)
    (fun W : {W : X.Opens // FormallyUnramified (W.ι ≫ f)} ↦ N.ι ⁻¹ᵁ W.1) ?_ ?_
  · rw [eq_top_iff]
    rintro x -
    obtain ⟨W, hxW, hW⟩ := (mem_unramifiedLocus_iff f x.1).mp x.2
    exact TopologicalSpace.Opens.mem_iSup.mpr ⟨⟨W, hW⟩, hxW⟩
  · rintro ⟨W, hW⟩
    rw [← Category.assoc, ← morphismRestrict_ι N.ι W, Category.assoc]
    exact IsZariskiLocalAtSource.comp hW _

/-- Composition with an open immersion on the target does not change the unramified locus. -/
theorem unramifiedLocus_comp_of_isOpenImmersion {Z : Scheme.{u}} (f : X ⟶ Y) (i : Y ⟶ Z)
    [IsOpenImmersion i] : unramifiedLocus (f ≫ i) = unramifiedLocus f := by
  refine SetLike.ext fun x ↦ ?_
  simp only [mem_unramifiedLocus_iff]
  refine exists_congr fun W ↦ and_congr_right fun _ ↦ ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← Category.assoc] at h
    exact FormallyUnramified.of_comp _ i
  · rw [← Category.assoc]
    exact MorphismProperty.comp_mem _ _ _ h (IsZariskiLocalAtSource.of_isOpenImmersion i)

/-- Restriction along an open immersion of the source. -/
theorem unramifiedLocus_isOpenImmersion_comp {S : Scheme.{u}} (h : S ⟶ X) [IsOpenImmersion h]
    (f : X ⟶ Y) : unramifiedLocus (h ≫ f) = h ⁻¹ᵁ unramifiedLocus f := by
  refine SetLike.ext fun x ↦ ?_
  constructor
  · intro hx
    obtain ⟨W, hxW, hW⟩ := (mem_unramifiedLocus_iff _ x).mp hx
    refine (mem_unramifiedLocus_iff f (h x)).mpr ⟨h ''ᵁ W, ⟨x, hxW, rfl⟩, ?_⟩
    rw [← Iso.inv_hom_id_assoc (h.isoImage W) ((h ''ᵁ W).ι ≫ f), ← Category.assoc
      (h.isoImage W).hom, Scheme.Hom.isoImage_hom_ι, Category.assoc,
      MorphismProperty.cancel_left_of_respectsIso (P := @FormallyUnramified)]
    exact hW
  · intro hx
    obtain ⟨W, hxW, hW⟩ := (mem_unramifiedLocus_iff f (h x)).mp hx
    refine (mem_unramifiedLocus_iff _ x).mpr ⟨h ⁻¹ᵁ W, hxW, ?_⟩
    rw [← Category.assoc, ← morphismRestrict_ι h W, Category.assoc]
    exact IsZariskiLocalAtSource.comp hW _

/-- A basic open of an affine source is a formally unramified chart exactly when the localized
algebra is formally unramified. -/
theorem formallyUnramified_basicOpen_iff {A B : CommRingCat.{u}} (φ : A ⟶ B) (b : B) :
    letI := φ.hom.toAlgebra
    FormallyUnramified ((Scheme.Opens.ι (X := Spec B) (PrimeSpectrum.basicOpen b)) ≫ Spec.map φ) ↔
      Algebra.FormallyUnramified A (Localization.Away b) := by
  let := φ.hom.toAlgebra
  rw [← basicOpenIsoSpecAway_hom_SpecMap, Category.assoc,
    MorphismProperty.cancel_left_of_respectsIso (P := @FormallyUnramified), ← Spec.map_comp,
    HasRingHomProperty.Spec_iff (P := @FormallyUnramified),
    ← RingHom.formallyUnramified_algebraMap]
  rfl

/-- A point of the unramified locus of `Spec B ⟶ Spec A` is in the algebraic unramified locus. -/
theorem mem_unramifiedLocus_of_mem_SpecMap {A B : CommRingCat.{u}} (φ : A ⟶ B) {x : Spec B}
    (hx : x ∈ unramifiedLocus (Spec.map φ)) :
    letI := φ.hom.toAlgebra
    x ∈ Algebra.unramifiedLocus A B := by
  let := φ.hom.toAlgebra
  obtain ⟨W, hxW, hW⟩ := (mem_unramifiedLocus_iff _ x).mp hx
  obtain ⟨_, ⟨_, ⟨b, rfl⟩, rfl⟩, hxb, hbW⟩ :=
    PrimeSpectrum.isBasis_basic_opens.exists_subset_of_mem_open hxW W.isOpen
  have hb : FormallyUnramified
      ((Scheme.Opens.ι (X := Spec B) (PrimeSpectrum.basicOpen b)) ≫ Spec.map φ) := by
    rw [← (Spec B).homOfLE_ι (V := W) (U := PrimeSpectrum.basicOpen b) hbW,
      Category.assoc]
    exact IsZariskiLocalAtSource.comp hW _
  exact (Algebra.basicOpen_subset_unramifiedLocus_iff.mpr
    ((formallyUnramified_basicOpen_iff φ b).mp hb)) hxb

/-- For a finite-type ring map, the unramified locus of `Spec B ⟶ Spec A` is the algebraic
unramified locus. -/
theorem mem_unramifiedLocus_SpecMap_iff {A B : CommRingCat.{u}} (φ : A ⟶ B)
    (hφ : φ.hom.FiniteType) (x : Spec B) :
    x ∈ unramifiedLocus (Spec.map φ) ↔
      (letI := φ.hom.toAlgebra; x ∈ Algebra.unramifiedLocus A B) := by
  let := φ.hom.toAlgebra
  refine ⟨mem_unramifiedLocus_of_mem_SpecMap φ, fun hx ↦ ?_⟩
  have : Algebra.FiniteType A B := hφ
  have : Algebra.IsUnramifiedAt A x.asIdeal := hx
  obtain ⟨b, hb, H⟩ := Algebra.exists_formallyUnramified_of_isUnramifiedAt (R := A) x.asIdeal
  exact (mem_unramifiedLocus_iff _ x).mpr ⟨_, hb, (formallyUnramified_basicOpen_iff φ b).mpr H⟩

/-- Between affine schemes, the unramified locus is read off from global sections. -/
theorem mem_unramifiedLocus_iff_of_isAffine {S T : Scheme.{u}} [IsAffine S] [IsAffine T]
    (k : S ⟶ T) (x : S) :
    x ∈ unramifiedLocus k ↔ S.isoSpec.hom x ∈ unramifiedLocus (Spec.map k.appTop) := by
  have hk : k = S.isoSpec.hom ≫ Spec.map k.appTop ≫ T.isoSpec.inv := by
    rw [← Category.assoc, Scheme.isoSpec_hom_naturality, Category.assoc, Iso.hom_inv_id,
      Category.comp_id]
  conv_lhs => rw [hk]
  rw [unramifiedLocus_isOpenImmersion_comp, unramifiedLocus_comp_of_isOpenImmersion]
  rfl

/-- The unramified locus of a morphism locally of finite type is compatible with arbitrary base
change. -/
theorem unramifiedLocus_of_isPullback {P X Y Y' : Scheme.{u}} {fst : P ⟶ X} {snd : P ⟶ Y'}
    {f : X ⟶ Y} {g : Y' ⟶ Y} (h : IsPullback fst snd f g) [LocallyOfFiniteType f] :
    unramifiedLocus snd = fst ⁻¹ᵁ unramifiedLocus f := by
  apply le_antisymm
  · intro x hx
    obtain ⟨_, ⟨U : Y.Opens, hU, rfl⟩, hxU, -⟩ := Y.isBasis_affineOpens.exists_subset_of_mem_open
      (Set.mem_univ (f (fst x))) isOpen_univ
    obtain ⟨_, ⟨V : X.Opens, hV, rfl⟩, hxV, hVU⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open
      hxU (f ⁻¹ᵁ U).2
    have hgx : snd x ∈ g ⁻¹ᵁ U := by
      change g (snd x) ∈ U
      rw [← Scheme.Hom.comp_apply, ← h.w, Scheme.Hom.comp_apply]
      exact hxU
    obtain ⟨_, ⟨U' : Y'.Opens, hU', rfl⟩, hxU', hU'U⟩ := Y'.isBasis_affineOpens.exists_subset_of_mem_open
      hgx (g ⁻¹ᵁ U).2
    have : IsAffine U := hU
    have : IsAffine V := hV
    have : IsAffine U' := hU'
    let φ := f.resLE U V hVU
    let γ := g.resLE U U' hU'U
    let m := pullback.map φ γ f g V.ι U'.ι U.ι (by simp [φ]) (by simp [γ])
    let x' := h.isoPullback.hom x
    have hfst' : pullback.fst f g x' = fst x := by
      rw [← Scheme.Hom.comp_apply, IsPullback.isoPullback_hom_fst]
    have hsnd' : pullback.snd f g x' = snd x := by
      rw [← Scheme.Hom.comp_apply, IsPullback.isoPullback_hom_snd]
    have hrange : x' ∈ Set.range m := by
      rw [Scheme.Pullback.range_map]
      refine ⟨?_, ?_⟩
      · change pullback.fst f g x' ∈ Set.range V.ι
        rw [hfst', Scheme.Opens.range_ι]
        exact hxV
      · change pullback.snd f g x' ∈ Set.range U'.ι
        rw [hsnd', Scheme.Opens.range_ι]
        exact hxU'
    obtain ⟨x₀, hx₀⟩ := hrange
    -- Transport the hypothesis to the affine pullback.
    have h₁ : x' ∈ unramifiedLocus (pullback.snd f g) := by
      have e : snd = h.isoPullback.hom ≫ pullback.snd f g :=
        (IsPullback.isoPullback_hom_snd h).symm
      rw [e, unramifiedLocus_isOpenImmersion_comp] at hx
      exact hx
    have h₂ : x₀ ∈ unramifiedLocus (pullback.snd φ γ) := by
      have e : m ≫ pullback.snd f g = pullback.snd φ γ ≫ U'.ι := pullback.lift_snd _ _ _
      rw [← unramifiedLocus_comp_of_isOpenImmersion _ U'.ι, ← e,
        unramifiedLocus_isOpenImmersion_comp]
      change m x₀ ∈ unramifiedLocus (pullback.snd f g)
      rw [hx₀]
      exact h₁
    -- The affine chart and the algebraic base change.
    let fst₀ := pullback.fst φ γ
    let snd₀ := pullback.snd φ γ
    have hφ : LocallyOfFiniteType φ := inferInstance
    have hφft : φ.appTop.hom.FiniteType :=
      HasRingHomProperty.appTop (P := @LocallyOfFiniteType) (f := φ) hφ
    have hP₀ := mem_unramifiedLocus_of_mem_SpecMap snd₀.appTop
      ((mem_unramifiedLocus_iff_of_isAffine snd₀ x₀).mp h₂)
    let _ : Algebra Γ(U, ⊤) Γ(V, ⊤) := φ.appTop.hom.toAlgebra
    let _ : Algebra Γ(U, ⊤) Γ(U', ⊤) := γ.appTop.hom.toAlgebra
    let _ : Algebra Γ(V, ⊤) Γ(pullback φ γ, ⊤) := fst₀.appTop.hom.toAlgebra
    let _ : Algebra Γ(U', ⊤) Γ(pullback φ γ, ⊤) := snd₀.appTop.hom.toAlgebra
    let _ : Algebra Γ(U, ⊤) Γ(pullback φ γ, ⊤) := (fst₀.appTop.hom.comp φ.appTop.hom).toAlgebra
    have : IsScalarTower Γ(U, ⊤) Γ(V, ⊤) Γ(pullback φ γ, ⊤) :=
      IsScalarTower.of_algebraMap_eq (fun _ ↦ rfl)
    have hw : φ.appTop ≫ fst₀.appTop = γ.appTop ≫ snd₀.appTop := by
      rw [← Scheme.Hom.comp_appTop, ← Scheme.Hom.comp_appTop, pullback.condition]
    have : IsScalarTower Γ(U, ⊤) Γ(U', ⊤) Γ(pullback φ γ, ⊤) :=
      IsScalarTower.of_algebraMap_eq (fun a ↦ congr(($hw).hom a))
    have hpo : Algebra.IsPushout Γ(U, ⊤) Γ(V, ⊤) Γ(U', ⊤) Γ(pullback φ γ, ⊤) :=
      CommRingCat.isPushout_iff_isPushout.mp
        (isPushout_appTop_of_isPullback (IsPullback.of_hasPullback φ γ))
    have : Algebra.IsPushout Γ(U, ⊤) Γ(U', ⊤) Γ(V, ⊤) Γ(pullback φ γ, ⊤) := hpo.symm
    have : Algebra.FiniteType Γ(U, ⊤) Γ(V, ⊤) := hφft
    have hV₀ := (mem_unramifiedLocus_baseChange_iff (A := Γ(U, ⊤)) (A' := Γ(U', ⊤))
      (B := Γ(V, ⊤)) (B' := Γ(pullback φ γ, ⊤)) _).mp hP₀
    have hcomap : PrimeSpectrum.comap (algebraMap Γ(V, ⊤) Γ(pullback φ γ, ⊤))
        ((pullback φ γ).isoSpec.hom x₀) = V.toScheme.isoSpec.hom (fst₀ x₀) := by
      change Spec.map fst₀.appTop ((pullback φ γ).isoSpec.hom x₀) = _
      rw [← Scheme.Hom.comp_apply, Scheme.isoSpec_hom_naturality, Scheme.Hom.comp_apply]
    rw [hcomap] at hV₀
    have hfst₀ : fst₀ x₀ ∈ unramifiedLocus φ :=
      (mem_unramifiedLocus_iff_of_isAffine φ (fst₀ x₀)).mpr
        ((mem_unramifiedLocus_SpecMap_iff φ.appTop hφft _).mpr hV₀)
    rw [← unramifiedLocus_comp_of_isOpenImmersion φ U.ι, Scheme.Hom.resLE_comp_ι,
      unramifiedLocus_isOpenImmersion_comp] at hfst₀
    have hm : m ≫ pullback.fst f g = fst₀ ≫ V.ι := pullback.lift_fst _ _ _
    change fst x ∈ unramifiedLocus f
    rw [← hfst', ← hx₀, ← Scheme.Hom.comp_apply, hm, Scheme.Hom.comp_apply]
    exact hfst₀
  · apply le_unramifiedLocus
    exact MorphismProperty.of_isPullback (P := @FormallyUnramified)
      ((isPullback_morphismRestrict fst (unramifiedLocus f)).paste_vert h) inferInstance

end Scheme

end Langlands.AlgebraicGeometry.UnramifiedLocus
