import Langlands.AlgebraicGeometry.IndSchemePresentation.ClosedSubfunctorStatement
import Mathlib.AlgebraicGeometry.IdealSheaf.Subscheme
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.RingTheory.Localization.Away.Basic

/-! # Presentations of closed subfunctors: proof -/

universe u v

open CategoryTheory AlgebraicGeometry Opposite

namespace Langlands.IndSchemePresentation

namespace ClosedSubfunctor

section Ideal

variable {k : CommRingCat.{u}} {F F' : CommAlgCat.{u} k ⥤ Type v} {α : F' ⟶ F}

/-- The pullback of `F'` along the point `x` of `F` is represented by a closed subscheme of
`Spec A`: for some ideal `I` of `A`, the image of `x` under a map of `k`-algebras `f : A ⟶ B`
comes from `F'` exactly when `f` kills `I`. -/
def ClosedAt (α : F' ⟶ F) {A : CommAlgCat.{u} k} (x : F.obj A) : Prop :=
  ∃ I : Ideal A, ∀ (B : CommAlgCat.{u} k) (f : A ⟶ B),
    F.map f x ∈ Set.range (α.app B) ↔ I ≤ RingHom.ker f.hom

/-- The ideal cutting out the pullback of `F'` along a point `x` of `F`. -/
noncomputable def idealOf {A : CommAlgCat.{u} k} {x : F.obj A} (hx : ClosedAt α x) : Ideal A :=
  hx.choose

theorem idealOf_spec {A : CommAlgCat.{u} k} {x : F.obj A} (hx : ClosedAt α x)
    (B : CommAlgCat.{u} k) (f : A ⟶ B) :
    F.map f x ∈ Set.range (α.app B) ↔ idealOf hx ≤ RingHom.ker f.hom :=
  hx.choose_spec B f

theorem idealOf_congr {A : CommAlgCat.{u} k} {x y : F.obj A} (e : x = y) (hx : ClosedAt α x)
    (hy : ClosedAt α y) : idealOf hx = idealOf hy := by
  subst e
  rfl

/-- The ideal of a closed subfunctor at a point is unique: test with `A → A / J`. -/
theorem le_of_spec {A : CommAlgCat.{u} k} (x : F.obj A) (I J : Ideal A)
    (hI : ∀ (B : CommAlgCat.{u} k) (f : A ⟶ B),
      F.map f x ∈ Set.range (α.app B) ↔ I ≤ RingHom.ker f.hom)
    (hJ : ∀ (B : CommAlgCat.{u} k) (f : A ⟶ B),
      F.map f x ∈ Set.range (α.app B) ↔ J ≤ RingHom.ker f.hom) : I ≤ J := by
  have hk : RingHom.ker (Ideal.Quotient.mkₐ k J) = J := by
    ext a
    simp [RingHom.mem_ker, Ideal.Quotient.eq_zero_iff_mem]
  have key := (hI _ (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k J))).mp
    ((hJ _ (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k J))).mpr ?_)
  · simpa [hk] using key
  · simp [hk]

theorem eq_idealOf {A : CommAlgCat.{u} k} {x : F.obj A} (hx : ClosedAt α x) (I : Ideal A)
    (hI : ∀ (B : CommAlgCat.{u} k) (f : A ⟶ B),
      F.map f x ∈ Set.range (α.app B) ↔ I ≤ RingHom.ker f.hom) :
    I = idealOf hx :=
  le_antisymm (le_of_spec x _ _ hI (idealOf_spec hx)) (le_of_spec x _ _ (idealOf_spec hx) hI)

theorem map_spec {A B : CommAlgCat.{u} k} (f : A ⟶ B) {x : F.obj A} (hx : ClosedAt α x)
    (C : CommAlgCat.{u} k) (g : B ⟶ C) :
    F.map g (F.map f x) ∈ Set.range (α.app C) ↔ (idealOf hx).map f.hom ≤ RingHom.ker g.hom := by
  rw [← Functor.map_comp_apply, idealOf_spec hx, Ideal.map_le_iff_le_comap]
  rfl

theorem ClosedAt.map {A B : CommAlgCat.{u} k} {x : F.obj A} (hx : ClosedAt α x) (f : A ⟶ B) :
    ClosedAt α (F.map f x) :=
  ⟨_, map_spec f hx⟩

theorem idealOf_map {A B : CommAlgCat.{u} k} (f : A ⟶ B) {x : F.obj A} (hx : ClosedAt α x)
    (hfx : ClosedAt α (F.map f x)) : idealOf hfx = (idealOf hx).map f.hom :=
  (eq_idealOf hfx _ (map_spec f hx)).symm

theorem mem_range_iff {A : CommAlgCat.{u} k} {x : F.obj A} (hx : ClosedAt α x) :
    x ∈ Set.range (α.app A) ↔ idealOf hx = ⊥ := by
  have key := idealOf_spec hx A (𝟙 A)
  rw [Functor.map_id_apply] at key
  rw [key, eq_bot_iff]
  constructor
  · intro hle a ha
    simpa using hle ha
  · intro hle a ha
    have := hle ha
    simp only [Submodule.mem_bot] at this
    simp [this]

/-- An ideal that vanishes after inverting each member of a family generating the unit ideal
is zero. -/
theorem eq_bot_of_map_away {A : Type*} [CommRing A] (J : Ideal A) {ι : Type*} (s : ι → A)
    (hs : Ideal.span (Set.range s) = ⊤)
    (hJ : ∀ i, J.map (algebraMap A (Localization.Away (s i))) = ⊥) : J = ⊥ := by
  rw [eq_bot_iff]
  intro a ha
  refine Submodule.mem_of_span_eq_top_of_smul_pow_mem ⊥ (Set.range s) hs a ?_
  rintro ⟨_, i, rfl⟩
  have h0 : algebraMap A (Localization.Away (s i)) a = 0 := by
    have := Ideal.mem_map_of_mem (algebraMap A (Localization.Away (s i))) ha
    rw [hJ i] at this
    simpa using this
  obtain ⟨⟨_, n, rfl⟩, hn⟩ :=
    (IsLocalization.map_eq_zero_iff (Submonoid.powers (s i)) _ a).mp h0
  exact ⟨n, by simpa using hn⟩

end Ideal

section Chart

variable {k : CommRingCat.{u}}

/-- The ring map `k → Γ(X, U)` given by the structure morphism of `X`. -/
noncomputable def structMap (X : Over (Spec k)) (U : X.left.Opens) : k ⟶ Γ(X.left, U) :=
  (Scheme.ΓSpecIso k).inv ≫ X.hom.appLE ⊤ U (by simp)

/-- `Γ(X, U)` is a `k`-algebra through the structure morphism of `X`. -/
@[reducible] noncomputable def sectAlgebra (X : Over (Spec k)) (U : X.left.Opens) :
    Algebra k Γ(X.left, U) :=
  (structMap X U).hom.toAlgebra

attribute [local instance] sectAlgebra

/-- The sections of `X` over `U` as a commutative `k`-algebra. -/
noncomputable abbrev sectAlg (X : Over (Spec k)) (U : X.left.Opens) : CommAlgCat.{u} k :=
  CommAlgCat.of k Γ(X.left, U)

theorem fromSpec_top_Spec (R : CommRingCat.{u}) :
    (isAffineOpen_top (Spec R)).fromSpec = Spec.map (Scheme.ΓSpecIso R).inv := by
  rw [IsAffineOpen.fromSpec_top, ← cancel_epi (Spec R).isoSpec.hom, Iso.hom_inv_id]
  exact (toSpecΓ_SpecMap_ΓSpecIso_inv R).symm

theorem fromSpec_hom (X : Over (Spec k)) {U : X.left.Opens} (hU : IsAffineOpen U) :
    hU.fromSpec ≫ X.hom = Spec.map (structMap X U) := by
  rw [← IsAffineOpen.SpecMap_appLE_fromSpec X.hom (isAffineOpen_top (Spec k)) hU (by simp),
    fromSpec_top_Spec, ← Spec.map_comp]
  rfl

/-- The open immersion `Spec Γ(X, U) → X` of an affine open, as a point of `X` over `k`. -/
noncomputable def chart (X : Over (Spec k)) (U : X.left.affineOpens) :
    (algSpec k).obj (op (sectAlg X U)) ⟶ X :=
  Over.homMk U.2.fromSpec (fromSpec_hom X U.2)

/-- Restriction of sections to a smaller open, as a map of `k`-algebras. -/
noncomputable def resAlg (X : Over (Spec k)) {U V : X.left.Opens} (hVU : V ≤ U) :
    sectAlg X U ⟶ sectAlg X V :=
  CommAlgCat.ofHom
    { toRingHom := (X.left.presheaf.map (homOfLE hVU).op).hom
      commutes' := fun r => by
        change (structMap X U ≫ X.left.presheaf.map (homOfLE hVU).op).hom r =
          (structMap X V).hom r
        simp only [structMap, Category.assoc]
        exact congrArg (fun f => CommRingCat.Hom.hom f r)
          (congrArg ((Scheme.ΓSpecIso k).inv ≫ ·) (Scheme.Hom.appLE_map _ _ _)) }

theorem resAlg_chart (X : Over (Spec k)) {U V : X.left.affineOpens} (hVU : V.1 ≤ U.1) :
    (algSpec k).map (resAlg X hVU).op ≫ chart X U = chart X V := by
  ext1
  show Spec.map (X.left.presheaf.map (homOfLE hVU).op) ≫ U.2.fromSpec = V.2.fromSpec
  exact IsAffineOpen.map_fromSpec U.2 V.2 (homOfLE hVU).op

/-- For a morphism `t : Spec C → X` landing in an affine open `U`, the ring map
`Γ(X, U) → C` of which it is the spectrum. -/
noncomputable def localHom {C : CommRingCat.{u}} {X : Scheme.{u}} (t : Spec C ⟶ X) (U : X.Opens)
    (hle : ⊤ ≤ t ⁻¹ᵁ U) : Γ(X, U) ⟶ C :=
  t.appLE U ⊤ hle ≫ (Scheme.ΓSpecIso C).hom

theorem specMap_localHom {C : CommRingCat.{u}} {X : Scheme.{u}} (t : Spec C ⟶ X) {U : X.Opens}
    (hU : IsAffineOpen U) (hle : ⊤ ≤ t ⁻¹ᵁ U) :
    Spec.map (localHom t U hle) ≫ hU.fromSpec = t := by
  rw [localHom, Spec.map_comp, Category.assoc,
    IsAffineOpen.SpecMap_appLE_fromSpec t hU (isAffineOpen_top _) hle, fromSpec_top_Spec,
    ← Category.assoc, ← Spec.map_comp, Iso.inv_hom_id, Spec.map_id, Category.id_comp]

/-- `localHom` as a map of `k`-algebras, for a point `t` of `X` over `k`. -/
noncomputable def localAlg (X : Over (Spec k)) {C : CommAlgCat.{u} k}
    (t : (algSpec k).obj (op C) ⟶ X) (U : X.left.affineOpens) (hle : ⊤ ≤ t.left ⁻¹ᵁ U.1) :
    sectAlg X U ⟶ C :=
  CommAlgCat.ofHom (X := Γ(X.left, U.1)) (Y := C)
    { toRingHom := (localHom t.left U.1 hle).hom
      commutes' := fun r => by
        have e : Spec.map (structMap X U ≫ localHom t.left U.1 hle) =
            Spec.map (CommRingCat.ofHom (algebraMap k C)) := by
          rw [Spec.map_comp, ← fromSpec_hom X U.2, ← Category.assoc,
            specMap_localHom t.left U.2 hle]
          exact Over.w t
        exact congrArg (fun f => f.hom r) (Spec.map_injective e) }

theorem localAlg_chart (X : Over (Spec k)) {C : CommAlgCat.{u} k}
    (t : (algSpec k).obj (op C) ⟶ X) (U : X.left.affineOpens) (hle : ⊤ ≤ t.left ⁻¹ᵁ U.1) :
    (algSpec k).map (localAlg X t U hle).op ≫ chart X U = t := by
  ext1
  show Spec.map (localHom t.left U.1 hle) ≫ U.2.fromSpec = t.left
  exact specMap_localHom t.left U.2 hle

end Chart

section Kernel

open Scheme

/-- If `t = Spec φ ≫ (Spec Γ(X, U) → X)` and `φ` kills `I(U)`, then `t` factors through the
closed subscheme of `I`, so `I` is contained in the kernel of `t`. -/
theorem le_ker_of_le {X : Scheme.{u}} (I : X.IdealSheafData) {C : CommRingCat.{u}}
    (t : Spec C ⟶ X) (U : X.affineOpens) (φ : Γ(X, U) ⟶ C)
    (ht : Spec.map φ ≫ U.2.fromSpec = t) (hφ : I.ideal U ≤ RingHom.ker φ.hom) : I ≤ t.ker := by
  have hφ' : CommRingCat.ofHom (Ideal.Quotient.mk (I.ideal U)) ≫
      CommRingCat.ofHom (Ideal.Quotient.lift (I.ideal U) φ.hom (fun a ha => RingHom.mem_ker.mp (hφ ha))) = φ := by
    ext a
    rfl
  have h1 : I.subschemeCover.f U ≫ I.subschemeι =
      Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.ideal U))) ≫ U.2.fromSpec :=
    (I.subschemeCover_map_subschemeι U).trans (I.glueDataObjι_ι U)
  have e : (Spec.map (CommRingCat.ofHom (Ideal.Quotient.lift (I.ideal U) φ.hom
      (fun a ha => RingHom.mem_ker.mp (hφ ha)))) ≫ I.subschemeCover.f U) ≫ I.subschemeι = t :=
    calc _ = Spec.map (CommRingCat.ofHom (Ideal.Quotient.lift (I.ideal U) φ.hom
          (fun a ha => RingHom.mem_ker.mp (hφ ha)))) ≫
          (Spec.map (CommRingCat.ofHom (Ideal.Quotient.mk (I.ideal U))) ≫ U.2.fromSpec) :=
        (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) h1)
      _ = Spec.map φ ≫ U.2.fromSpec := by rw [← Category.assoc, ← Spec.map_comp, hφ']
      _ = t := ht
  rw [← e]
  calc I = I.subschemeι.ker := I.ker_subschemeι.symm
    _ ≤ _ := Scheme.Hom.le_ker_comp _ _

/-- Conversely, if `I` is contained in the kernel of `t`, then `φ` kills `I(U)`. -/
theorem le_ker_localHom {X : Scheme.{u}} (I : X.IdealSheafData) {C : CommRingCat.{u}}
    (t : Spec C ⟶ X) (U : X.affineOpens) (hle : ⊤ ≤ t ⁻¹ᵁ U.1) (hI : I ≤ t.ker) :
    I.ideal U ≤ RingHom.ker (localHom t U.1 hle).hom := by
  intro s hs
  have h0 : (t.app U).hom s = 0 := Scheme.Hom.ideal_ker_le t U (hI U hs)
  simp [localHom, Scheme.Hom.appLE, h0]

set_option backward.isDefEq.respectTransparency.types false in
/-- Containment in the kernel can be checked on an open cover of the source. -/
theorem le_ker_of_openCover {X Y : Scheme.{u}} (f : X ⟶ Y) (𝒰 : X.OpenCover)
    (I : Y.IdealSheafData) (hI : ∀ i, I ≤ (𝒰.f i ≫ f).ker) : I ≤ f.ker := by
  rw [Scheme.Hom.ker, IdealSheafData.le_ofIdeals_iff]
  intro U s hs
  simp only [RingHom.mem_ker]
  apply X.IsSheaf.section_ext
  rintro x hxU
  obtain ⟨i, x, rfl⟩ := 𝒰.exists_eq x
  simp only [homOfLE_leOfHom, map_zero, exists_and_left]
  refine ⟨𝒰.f i ''ᵁ 𝒰.f i ⁻¹ᵁ f ⁻¹ᵁ U.1, ⟨_, hxU, rfl⟩,
    Set.image_preimage_subset (𝒰.f i) (f ⁻¹ᵁ U), ?_⟩
  apply ((𝒰.f i).appIso _).commRingCatIsoToRingEquiv.injective
  rw [map_zero, ← RingEquiv.coe_toRingHom, Iso.commRingCatIsoToRingEquiv_toRingHom,
    Scheme.Hom.appIso_hom']
  simp only [homOfLE_leOfHom, Scheme.Hom.app_eq_appLE, ← RingHom.comp_apply,
    ← CommRingCat.hom_comp, Scheme.Hom.appLE_map, Scheme.Hom.appLE_comp_appLE]
  simpa [Scheme.Hom.appLE] using! Scheme.Hom.ideal_ker_le _ _ (hI i U hs)

end Kernel

section Sheaf

variable {k : CommRingCat.{u}} {F F' : CommAlgCat.{u} k ⥤ Type v} {α : F' ⟶ F}

/-- A scheme `Y` over `k` with a natural map from its points over `k` to `F`, as each stage of
a presentation of `F` has. -/
structure SchemePoints (F : CommAlgCat.{u} k ⥤ Type v) where
  /-- The scheme over `k`. -/
  Y : Over (Spec k)
  /-- The map from points of `Y` to `F`. -/
  pts (A : CommAlgCat.{u} k) : ((algSpec k).obj (op A) ⟶ Y) → F.obj A
  natural {A B : CommAlgCat.{u} k} (f : A ⟶ B) (t : (algSpec k).obj (op A) ⟶ Y) :
    F.map f (pts A t) = pts B ((algSpec k).map f.op ≫ t)

/-- The pullback of `F'` along every point of `Y` is represented by a closed subscheme. -/
def SchemePoints.IsClosed (S : SchemePoints F) (α : F' ⟶ F) : Prop :=
  ∀ (A : CommAlgCat.{u} k) (t : (algSpec k).obj (op A) ⟶ S.Y), ClosedAt α (S.pts A t)

variable (S : SchemePoints F) (hS : S.IsClosed α)

/-- The ideal sheaf on `Y` cutting out the pullback of `F'`: on an affine open `U` it is the
ideal of the point of `F` given by the chart `Spec Γ(U) → Y`. -/
noncomputable def idealSheaf : S.Y.left.IdealSheafData where
  ideal U := idealOf (hS _ (chart S.Y U))
  map_ideal_basicOpen U f := by
    have hle : (S.Y.left.affineBasicOpen f).1 ≤ U.1 := by
      rw [Scheme.affineBasicOpen_coe]
      exact S.Y.left.basicOpen_le f
    have e := idealOf_map (resAlg S.Y hle) (hS _ (chart S.Y U)) ((hS _ _).map _)
    have e' : idealOf (hS _ (chart S.Y (S.Y.left.affineBasicOpen f))) =
        idealOf ((hS _ (chart S.Y U)).map (resAlg S.Y hle)) := by
      apply idealOf_congr
      rw [S.natural, resAlg_chart S.Y (V := S.Y.left.affineBasicOpen f) hle]
    exact (e'.trans e).symm

/-- For a point `t` of `Y` landing in an affine open `U`, the ideal of the pullback of `F'`
along `t` is the image of the ideal sheaf on `U`. -/
theorem idealOf_points_eq_map {C : CommAlgCat.{u} k} (t : (algSpec k).obj (op C) ⟶ S.Y)
    (U : S.Y.left.affineOpens) (hle : ⊤ ≤ t.left ⁻¹ᵁ U.1) :
    idealOf (hS C t) = ((idealSheaf S hS).ideal U).map (localAlg S.Y t U hle).hom := by
  have e := idealOf_map (localAlg S.Y t U hle) (hS _ (chart S.Y U)) ((hS _ _).map _)
  have e' : idealOf (hS C t) = idealOf ((hS _ (chart S.Y U)).map (localAlg S.Y t U hle)) := by
    apply idealOf_congr
    rw [S.natural, localAlg_chart]
  exact e'.trans e

/-- A point of `Y` landing in an affine open comes from `F'` exactly when the ideal sheaf is
contained in its kernel. -/
theorem mem_range_iff_le_ker_of_le {C : CommAlgCat.{u} k} (t : (algSpec k).obj (op C) ⟶ S.Y)
    (U : S.Y.left.affineOpens) (hle : ⊤ ≤ t.left ⁻¹ᵁ U.1) :
    S.pts C t ∈ Set.range (α.app C) ↔ idealSheaf S hS ≤ t.left.ker := by
  rw [mem_range_iff (hS C t), idealOf_points_eq_map S hS t U hle, Ideal.map_eq_bot_iff_le_ker]
  constructor
  · intro hk
    exact ClosedSubfunctor.le_ker_of_le _ t.left U (localHom t.left U.1 hle)
      (specMap_localHom t.left U.2 hle) hk
  · intro hI
    exact le_ker_localHom _ t.left U hle hI

/-- A point of `Y` comes from `F'` exactly when the ideal sheaf is contained in its kernel. -/
theorem mem_range_iff_le_ker {C : CommAlgCat.{u} k} (t : (algSpec k).obj (op C) ⟶ S.Y) :
    S.pts C t ∈ Set.range (α.app C) ↔ idealSheaf S hS ≤ t.left.ker := by
  classical
  have hloc : ∀ p : PrimeSpectrum C, ∃ (U : S.Y.left.affineOpens) (b : C),
      p ∈ PrimeSpectrum.basicOpen b ∧
        ∀ q ∈ PrimeSpectrum.basicOpen b, t.left q ∈ U.1 := by
    intro p
    obtain ⟨_, ⟨U, hU, rfl⟩, hpU, -⟩ :=
      S.Y.left.isBasis_affineOpens.exists_subset_of_mem_open (Set.mem_univ (t.left p))
        isOpen_univ
    let V : Set (PrimeSpectrum C) := (t.left ⁻¹ᵁ U).1
    have hV : IsOpen V := (t.left ⁻¹ᵁ U).2
    obtain ⟨_, ⟨b, rfl⟩, hpb, hbU⟩ :=
      PrimeSpectrum.isTopologicalBasis_basic_opens.exists_subset_of_mem_open
        (show p ∈ V from hpU) hV
    exact ⟨⟨U, hU⟩, b, hpb, fun q hq => hbU hq⟩
  choose U b hpb hbU using hloc
  have hs : Ideal.span (Set.range b) = ⊤ := by
    by_contra hne
    obtain ⟨m, hm, hle⟩ := Ideal.exists_le_maximal _ hne
    exact (PrimeSpectrum.mem_basicOpen _ _).mp (hpb ⟨m, hm.isPrime⟩)
      (hle (Ideal.subset_span ⟨⟨m, hm.isPrime⟩, rfl⟩))
  let g : ∀ p, C ⟶ CommAlgCat.of k (Localization.Away (b p)) := fun p =>
    CommAlgCat.ofHom (IsScalarTower.toAlgHom k C (Localization.Away (b p)))
  have hle : ∀ p, ⊤ ≤ ((algSpec k).map (g p).op ≫ t).left ⁻¹ᵁ (U p).1 := by
    intro p x _
    apply hbU p
    have hx : PrimeSpectrum.comap (algebraMap C (Localization.Away (b p))) x ∈
        Set.range (PrimeSpectrum.comap (algebraMap C (Localization.Away (b p)))) := ⟨x, rfl⟩
    rw [PrimeSpectrum.localization_away_comap_range (Localization.Away (b p)) (b p)] at hx
    exact hx
  have hA : ∀ p, S.pts _ ((algSpec k).map (g p).op ≫ t) ∈ Set.range (α.app _) ↔
      idealSheaf S hS ≤ ((algSpec k).map (g p).op ≫ t).left.ker := fun p =>
    mem_range_iff_le_ker_of_le S hS _ (U p) (hle p)
  have hmap : ∀ p, idealOf (hS _ ((algSpec k).map (g p).op ≫ t)) =
      (idealOf (hS C t)).map (algebraMap C (Localization.Away (b p))) := by
    intro p
    rw [idealOf_congr (S.natural (g p) t).symm _ ((hS C t).map (g p)), idealOf_map]
    rfl
  rw [mem_range_iff (hS C t)]
  constructor
  · intro h0
    apply le_ker_of_openCover t.left
      (Scheme.affineOpenCoverOfSpanRangeEqTop (R := CommRingCat.of C) b hs).openCover
    exact fun p : PrimeSpectrum C =>
      (hA p).mp (by rw [mem_range_iff (hS _ _), hmap p, h0, Ideal.map_bot])
    -- the cover pieces are the restrictions of `t` to the basic opens
  · intro hI
    apply eq_bot_of_map_away _ b hs
    intro p
    rw [← hmap p, ← mem_range_iff (hS _ _)]
    exact (hA p).mpr (hI.trans (Scheme.Hom.le_ker_comp _ _))

/-- If every point over `k` of `Y'` is sent by `f` to a point of `Y` whose image in `F` comes
from `F'`, then the ideal sheaf is contained in the kernel of `f`. -/
theorem le_ker_of_points {Y' : Over (Spec k)} (f : Y' ⟶ S.Y)
    (hf : ∀ (C : CommAlgCat.{u} k) (y : (algSpec k).obj (op C) ⟶ Y'),
      S.pts C (y ≫ f) ∈ Set.range (α.app C)) :
    idealSheaf S hS ≤ f.left.ker := by
  apply ClosedSubfunctor.le_ker_of_openCover f.left Y'.left.affineOpenCover.openCover
  intro i
  let φ : k ⟶ Y'.left.affineOpenCover.X i :=
    Spec.preimage (Y'.left.affineOpenCover.f i ≫ Y'.hom)
  let _ : Algebra k (Y'.left.affineOpenCover.X i) := φ.hom.toAlgebra
  let y : (algSpec k).obj (op (CommAlgCat.of k (Y'.left.affineOpenCover.X i))) ⟶ Y' :=
    Over.homMk (Y'.left.affineOpenCover.f i)
      (Spec.map_preimage (Y'.left.affineOpenCover.f i ≫ Y'.hom)).symm
  exact (mem_range_iff_le_ker S hS (y ≫ f)).mp (hf _ y)

/-- The closed subscheme of `Y` cut out by `idealSheaf`, over `k` through `Y`. -/
noncomputable abbrev closedPart : Over (Spec k) :=
  Over.mk ((idealSheaf S hS).subschemeι ≫ S.Y.hom)

/-- The inclusion of the closed subscheme into `Y`. -/
noncomputable def closedPartι : closedPart S hS ⟶ S.Y :=
  Over.homMk (idealSheaf S hS).subschemeι rfl

instance isClosedImmersion_closedPartι : IsClosedImmersion (closedPartι S hS).left :=
  inferInstanceAs (IsClosedImmersion (idealSheaf S hS).subschemeι)

/-- Points of the closed subscheme give points of `F` that come from `F'`. -/
theorem points_closedPartι_mem {C : CommAlgCat.{u} k}
    (y : (algSpec k).obj (op C) ⟶ closedPart S hS) :
    S.pts C (y ≫ closedPartι S hS) ∈ Set.range (α.app C) := by
  rw [mem_range_iff_le_ker S hS]
  calc idealSheaf S hS = (idealSheaf S hS).subschemeι.ker :=
        (Scheme.IdealSheafData.ker_subschemeι _).symm
    _ ≤ (y.left ≫ (idealSheaf S hS).subschemeι).ker := Scheme.Hom.le_ker_comp _ _

/-- A morphism to `Y` whose kernel contains the ideal sheaf factors through the closed
subscheme. -/
noncomputable def liftClosedPart {Y' : Over (Spec k)} (t : Y' ⟶ S.Y)
    (ht : idealSheaf S hS ≤ t.left.ker) : Y' ⟶ closedPart S hS :=
  Over.homMk (IsClosedImmersion.lift (idealSheaf S hS).subschemeι t.left
      ((Scheme.IdealSheafData.ker_subschemeι _).le.trans ht))
    (by
      change _ ≫ (idealSheaf S hS).subschemeι ≫ S.Y.hom = Y'.hom
      rw [← Category.assoc, IsClosedImmersion.lift_fac]
      exact Over.w t)

theorem liftClosedPart_closedPartι {Y' : Over (Spec k)} (t : Y' ⟶ S.Y)
    (ht : idealSheaf S hS ≤ t.left.ker) :
    liftClosedPart S hS t ht ≫ closedPartι S hS = t := by
  ext1
  exact IsClosedImmersion.lift_fac (idealSheaf S hS).subschemeι t.left _

/-- The point of `F'` attached to a point of the closed subscheme. -/
noncomputable def closedPoints (A : CommAlgCat.{u} k)
    (y : (algSpec k).obj (op A) ⟶ closedPart S hS) : F'.obj A :=
  (points_closedPartι_mem S hS y).choose

theorem app_closedPoints (A : CommAlgCat.{u} k)
    (y : (algSpec k).obj (op A) ⟶ closedPart S hS) :
    α.app A (closedPoints S hS A y) = S.pts A (y ≫ closedPartι S hS) :=
  (points_closedPartι_mem S hS y).choose_spec

theorem closedPoints_injective (hinj : ∀ A, Function.Injective (S.pts A)) (A : CommAlgCat.{u} k) :
    Function.Injective (closedPoints S hS A) := by
  intro y y' e
  have e' := congrArg (α.app A) e
  rw [app_closedPoints, app_closedPoints] at e'
  have e'' := congrArg CommaMorphism.left (hinj A e')
  ext1
  exact (cancel_mono (closedPartι S hS).left).mp e''

theorem closedPoints_natural (h₁ : ∀ A, Function.Injective (α.app A))
    {A B : CommAlgCat.{u} k} (f : A ⟶ B) (x : (algSpec k).obj (op A) ⟶ closedPart S hS) :
    F'.map f (closedPoints S hS A x) = closedPoints S hS B ((algSpec k).map f.op ≫ x) := by
  apply h₁ B
  rw [NatTrans.naturality_apply, app_closedPoints, app_closedPoints, S.natural]
  exact congrArg _ (Category.assoc _ _ _).symm

end Sheaf

section Presentation

variable {k : CommRingCat.{u}} {F F' : CommAlgCat.{u} k ⥤ Type v} {α : F' ⟶ F}

/-- The `n`-th stage of a presentation, with its points. -/
abbrev ofStage (P : IndSchemePresentation F) (n : ℕ) : SchemePoints F :=
  ⟨P.X n, P.points n, P.natural n⟩

theorem isClosed_ofStage (h : IsClosedImmersionOnAffines α) (P : IndSchemePresentation F)
    (n : ℕ) : (ofStage P n).IsClosed α :=
  fun A _ => h.2 A _

/-- The `n`-th stage of the presentation of the closed subfunctor: the closed subscheme of the
`n`-th stage of `P` cut out by `idealSheaf`. -/
noncomputable abbrev stage (h : IsClosedImmersionOnAffines α) (P : IndSchemePresentation F)
    (n : ℕ) : Over (Spec k) :=
  closedPart (ofStage P n) (isClosed_ofStage h P n)

/-- The inclusion of the closed subscheme into the `n`-th stage of `P`. -/
noncomputable abbrev stageι (h : IsClosedImmersionOnAffines α) (P : IndSchemePresentation F)
    (n : ℕ) : stage h P n ⟶ P.X n :=
  closedPartι (ofStage P n) (isClosed_ofStage h P n)

/-- The transition maps between the closed subschemes, restricting those of `P`. -/
noncomputable def stageStep (h : IsClosedImmersionOnAffines α) (P : IndSchemePresentation F)
    (n : ℕ) : stage h P n ⟶ stage h P (n + 1) :=
  liftClosedPart _ _ (stageι h P n ≫ P.step n)
    (le_ker_of_points _ _ _ fun C y => by
      have e := P.compatible n C (y ≫ stageι h P n)
      rw [Category.assoc] at e
      exact (congrArg (· ∈ Set.range (α.app C)) e).mpr (points_closedPartι_mem _ _ y))

theorem stageStep_stageι (h : IsClosedImmersionOnAffines α) (P : IndSchemePresentation F)
    (n : ℕ) : stageStep h P n ≫ stageι h P (n + 1) = stageι h P n ≫ P.step n :=
  liftClosedPart_closedPartι _ _ _ _

theorem isClosedImmersion_stageStep (h : IsClosedImmersionOnAffines α)
    (P : IndSchemePresentation F) (n : ℕ) : IsClosedImmersion (stageStep h P n).left := by
  have := P.closed n
  have : IsClosedImmersion ((stageStep h P n).left ≫ (stageι h P (n + 1)).left) := by
    rw [← Over.comp_left, stageStep_stageι, Over.comp_left]
    infer_instance
  exact IsClosedImmersion.of_comp_isClosedImmersion _ (stageι h P (n + 1)).left

theorem exhaustive_closedPoints (h : IsClosedImmersionOnAffines α)
    (P : IndSchemePresentation F) (A : CommAlgCat.{u} k) (x : F'.obj A) :
    ∃ n, x ∈ Set.range (closedPoints (ofStage P n) (isClosed_ofStage h P n) A) := by
  obtain ⟨n, t, ht⟩ := P.exhaustive A (α.app A x)
  have hI : idealSheaf (ofStage P n) (isClosed_ofStage h P n) ≤ t.left.ker :=
    (mem_range_iff_le_ker (ofStage P n) (isClosed_ofStage h P n) t).mp ⟨x, ht.symm⟩
  refine ⟨n, liftClosedPart (ofStage P n) (isClosed_ofStage h P n) t hI, h.1 A ?_⟩
  exact (app_closedPoints (ofStage P n) (isClosed_ofStage h P n) A
      (liftClosedPart (ofStage P n) (isClosed_ofStage h P n) t hI)).trans
    ((congrArg (P.points n A)
      (liftClosedPart_closedPartι (ofStage P n) (isClosed_ofStage h P n) t hI)).trans ht)

/-- The presentation of the closed subfunctor by the closed subschemes of the stages of `P`. -/
noncomputable def presentation (h : IsClosedImmersionOnAffines α)
    (P : IndSchemePresentation F) : IndSchemePresentation F' where
  X := stage h P
  step := stageStep h P
  closed := isClosedImmersion_stageStep h P
  points n := closedPoints (ofStage P n) (isClosed_ofStage h P n)
  injective n := closedPoints_injective _ _ (P.injective n)
  natural n := closedPoints_natural _ _ h.1
  compatible n A x := by
    apply h.1 A
    rw [app_closedPoints, app_closedPoints]
    have e : (x ≫ stageStep h P n) ≫ stageι h P (n + 1) = (x ≫ stageι h P n) ≫ P.step n :=
      (Category.assoc _ _ _).trans
        ((congrArg (x ≫ ·) (stageStep_stageι h P n)).trans (Category.assoc _ _ _).symm)
    exact (congrArg (P.points (n + 1) A) e).trans (P.compatible n A _)
  exhaustive A x := exhaustive_closedPoints h P A x

/-- A closed immersion followed by an H-projective morphism is H-projective. -/
theorem isProjectiveMorphism_comp {X Y S : Scheme.{u}} (i : X ⟶ Y) [IsClosedImmersion i]
    (f : Y ⟶ S) (hf : IsProjectiveMorphism f) : IsProjectiveMorphism (i ≫ f) := by
  obtain ⟨n, j, hj, rfl⟩ := hf
  have := hj
  exact ⟨n, i ≫ j, inferInstance, Category.assoc _ _ _⟩

end Presentation

end ClosedSubfunctor

open ClosedSubfunctor in
/-- A closed subfunctor of a functor with a sequential presentation is presented by the
closed subschemes of the stages that represent it. -/
theorem closedSubfunctorStatement : ClosedSubfunctorStatement.{u, v} := by
  intro k F F' α h P
  refine ⟨presentation h P, stageι h P, fun n => isClosedImmersion_closedPartι _ _,
    fun n A y => app_closedPoints _ _ A y, fun hP n => ?_, fun hP n => ?_⟩
  · exact isProjectiveMorphism_comp (idealSheaf _ (isClosed_ofStage h P n)).subschemeι
      (P.X n).hom (hP n)
  · have := (hP n).1
    have := (hP n).2
    change LocallyOfFiniteType ((idealSheaf _ (isClosed_ofStage h P n)).subschemeι ≫
        (P.X n).hom) ∧ QuasiCompact ((idealSheaf _ (isClosed_ofStage h P n)).subschemeι ≫
        (P.X n).hom)
    exact ⟨inferInstance, inferInstance⟩

end Langlands.IndSchemePresentation
