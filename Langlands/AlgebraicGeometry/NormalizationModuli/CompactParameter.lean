import Langlands.AlgebraicGeometry.NormalizationModuli.ProductFields
import Langlands.AlgebraicGeometry.FiniteFlatSubschemeParameter
import WeilConjectures.Mathlib.AlgebraicGeometry.IdealSheaf.Affine

/-! # Quasi-compactness of parameters of flat subschemes of a finite scheme -/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

universe u

noncomputable section

namespace Langlands.AlgebraicGeometry.NormalizationModuli

open Scheme.IdealSheafData FiniteFlatSubschemeParameter

variable {S P : Scheme.{u}} {ι : Type u} (K : ι → Type u) [∀ i, Field (K i)]

/-- The inclusion of an individual factor point. -/
def factorPoint (i : ι) : Spec (.of (K i)) ⟶ Spec (.of (∀ i, K i)) :=
  Spec.map (CommRingCat.ofHom (Pi.evalRingHom K i))

instance (i : ι) : IsClosedImmersion (factorPoint K i) := by
  classical
  apply IsClosedImmersion.spec_of_surjective
  intro x
  exact ⟨Pi.single i x, Pi.single_eq_same i x⟩

/-- A relative extension property for maps from field spectra. The base map
from the spectrum of the product is prescribed. -/
def ExtendsFieldPoints (p : P ⟶ S) : Prop :=
  ∀ {ι : Type u} (K : ι → Type u) [∀ i, Field (K i)]
    (g : Spec (.of (∀ i, K i)) ⟶ S) (t : ∀ i, Spec (.of (K i)) ⟶ P),
    (∀ i, t i ≫ p = factorPoint K i ≫ g) →
    ∃ r : Spec (.of (∀ i, K i)) ⟶ P, r ≫ p = g ∧ ∀ i, factorPoint K i ≫ r = t i

lemma extend_affine [IsAffine S] (t : ∀ i, Spec (.of (K i)) ⟶ S) :
    ∃ g : Spec (.of (∀ i, K i)) ⟶ S, ∀ i, factorPoint K i ≫ g = t i := by
  let a := fun i => (t i).appTop ≫ (Scheme.ΓSpecIso (.of (K i))).hom
  let b := CommRingCat.ofHom (RingHom.pi fun i => (a i).hom)
  refine ⟨Spec.map b ≫ S.isoSpec.inv, fun i => ?_⟩
  have he : b ≫ CommRingCat.ofHom (Pi.evalRingHom K i) = a i := rfl
  rw [factorPoint, ← Category.assoc, ← Spec.map_comp, he]
  dsimp only [a]
  rw [Spec.map_comp, Category.assoc, Scheme.isoSpec_inv_naturality,
    ← Scheme.isoSpec_Spec_hom, Iso.hom_inv_id_assoc]

/-- Applying extension to the entire family of residue fields over each affine
open gives an affine scheme mapping onto the preimage of that open. -/
theorem ExtendsFieldPoints.quasiCompact {p : P ⟶ S} (hp : ExtendsFieldPoints p) :
    QuasiCompact p := by
  rw [quasiCompact_iff_forall_isAffineOpen]
  intro U hU
  let V := p ⁻¹ᵁ U
  let K := fun i : V.toScheme => (V.toScheme.residueField i : Type u)
  let : ∀ i, Field (K i) := fun i => inferInstanceAs (Field (V.toScheme.residueField i))
  let t := fun i : V.toScheme => V.toScheme.fromSpecResidueField i
  let q := p.resLE U V le_rfl
  have : IsAffine U.toScheme := hU
  obtain ⟨g, hg⟩ := extend_affine K fun i => t i ≫ q
  obtain ⟨r, hr, ht⟩ := hp K (g ≫ U.ι) (fun i => t i ≫ V.ι) fun i => by
    rw [Category.assoc, ← Category.assoc (factorPoint K i), hg, Category.assoc]
    rw [show q ≫ U.ι = V.ι ≫ p from Scheme.Hom.resLE_comp_ι ..]
  have he : Set.range r = (V : Set P) := by
    ext x
    constructor
    · rintro ⟨z, rfl⟩
      change (r ≫ p) z ∈ U
      rw [hr]
      exact (g z).property
    · intro hx
      let i : V.toScheme := ⟨x, hx⟩
      let z : Spec (V.toScheme.residueField i) := default
      refine ⟨factorPoint K i z, ?_⟩
      change (factorPoint K i ≫ r) z = x
      rw [ht]
      change V.ι (V.toScheme.fromSpecResidueField i z) = x
      rw [Scheme.fromSpecResidueField_apply]
      rfl
  exact he ▸ isCompact_range r.continuous

lemma flat_to_pi_fields {Z : Scheme.{u}} [IsAffine Z] (f : Z ⟶ Spec (.of (∀ i, K i))) :
    Flat f := by
  rw [HasRingHomProperty.iff_of_isAffine (P := @Flat),
    ← RingHom.Flat.respectsIso.cancel_left_isIso (Scheme.ΓSpecIso (.of (∀ i, K i))).inv]
  let := (f.appTop.hom.comp (Scheme.ΓSpecIso (.of (∀ i, K i))).inv.hom).toAlgebra
  rw [RingHom.Flat]
  exact flat_pi_fields K _

lemma lfp_of_fg {Z : Scheme.{u}} [IsAffine Z] {I : Z.IdealSheafData}
    (h : (I.ideal ⟨⊤, isAffineOpen_top Z⟩).FG) : LocallyOfFinitePresentation I.subschemeι := by
  obtain ⟨ha, hs⟩ := IsClosedImmersion.isAffine_surjective_of_isAffine I.subschemeι
  rw [HasRingHomProperty.iff_of_isAffine (P := @LocallyOfFinitePresentation)]
  refine RingHom.FinitePresentation.of_surjective I.subschemeι.appTop.hom hs ?_
  exact (I.ker_subschemeι_app ⟨⊤, isAffineOpen_top Z⟩).symm ▸ h

/-- Combine arbitrary closed subschemes over the individual factors into one
flat family of finite presentation. -/
theorem combine_fibres {Z : Scheme.{u}} {Y : ι → Scheme.{u}}
    (f : Z ⟶ Spec (.of (∀ i, K i))) [IsFinite f] [LocallyOfFinitePresentation f]
    (p : ∀ i, Y i ⟶ Spec (.of (K i))) (b : ∀ i, Y i ⟶ Z)
    (sq : ∀ i, IsPullback (b i) (p i) f (factorPoint K i)) (I : ∀ i, (Y i).IdealSheafData) :
    ∃ J : Z.IdealSheafData, Flat (J.subschemeι ≫ f) ∧
      LocallyOfFinitePresentation (J.subschemeι ≫ f) ∧ ∀ i, J.comap (b i) = I i := by
  have : IsAffine Z := isAffine_of_isAffineHom f
  have hcl (i : ι) : IsClosedImmersion (b i) :=
    MorphismProperty.of_isPullback (P := @IsClosedImmersion) (sq i).flip inferInstance
  have hY (i : ι) : IsAffine (Y i) := isAffine_of_isAffineHom (b i)
  let u := (Scheme.ΓSpecIso (.of (∀ i, K i))).inv ≫ f.appTop
  let v := fun i => (Scheme.ΓSpecIso (.of (K i))).inv ≫ (p i).appTop
  let := u.hom.toAlgebra
  let : ∀ i, Algebra (K i) Γ(Y i, ⊤) := fun i => (v i).hom.toAlgebra
  have : Module.Finite (∀ i, K i) Γ(Z, ⊤) := f.finite_appTop.comp
    (RingHom.Finite.of_surjective _ (ConcreteCategory.bijective_of_isIso
      (Scheme.ΓSpecIso (.of (∀ i, K i))).inv).surjective)
  have he (i : ι) : u ≫ (b i).appTop = CommRingCat.ofHom (Pi.evalRingHom K i) ≫ v i := by
    dsimp only [u, v]
    rw [Category.assoc, ← Scheme.Hom.comp_appTop, (sq i).w, Scheme.Hom.comp_appTop,
      ← Category.assoc (CommRingCat.ofHom _), Scheme.ΓSpecIso_inv_naturality, Category.assoc]
    rfl
  obtain ⟨L, hL, hI⟩ := exists_fg_ideal_pi K (C := fun i => Γ(Y i, ⊤)) (Pi.evalRingHom K)
    (fun i => (b i).appTop.hom) (fun x => ⟨x, rfl⟩)
    (fun i => (IsClosedImmersion.isAffine_surjective_of_isAffine (b i)).2)
    (fun i r => DFunLike.congr_fun (congrArg CommRingCat.Hom.hom (he i)) r)
    (fun i => (I i).ideal ⟨⊤, isAffineOpen_top (Y i)⟩)
  have hl : LocallyOfFinitePresentation (ofIdealTop L).subschemeι :=
    lfp_of_fg (by rwa [ideal_top_ofIdealTop])
  have := isAffine_of_isAffineHom (ofIdealTop L).subschemeι
  refine ⟨ofIdealTop L, flat_to_pi_fields K _, inferInstance, fun i => ext_of_isAffine ?_⟩
  rw [ideal_top_comap_of_isAffine, ideal_top_ofIdealTop]
  exact hI i

lemma parameter_eval_injective {X T : Over S} (D : Parameter X) :
    Function.Injective (D.eval X (T := T)) := by
  intro r s he
  have sq := (HilbertSchemeUniversalFamily.isPullback_comap (testMap X s) D.ideal).flip.paste_vert
    (testMap_isPullback X s)
  exact (D.classifies T (D.eval X s)
    (MorphismProperty.of_isPullback (P := @Flat) sq D.flat)
    (MorphismProperty.of_isPullback (P := @LocallyOfFinitePresentation) sq D.finitelyPresented)).unique he rfl

/-- A parameter for flat, finitely presented closed subschemes of a finite,
finitely presented scheme extends all field-valued points simultaneously. -/
theorem parameter_extends {X : Over S} [IsFinite X.hom] [LocallyOfFinitePresentation X.hom]
    (D : Parameter X) : ExtendsFieldPoints D.base.hom := by
  intro ι K _ g t ht
  let T := Over.mk g
  let F := fun i => Over.mk (factorPoint K i ≫ g)
  let v : ∀ i, F i ⟶ T := fun i => Over.homMk (factorPoint K i) rfl
  let s : ∀ i, F i ⟶ D.base := fun i => Over.homMk (t i) (ht i)
  obtain ⟨J, hJ, hfp, he⟩ := combine_fibres K (pullback.snd X.hom g)
    (fun i => pullback.snd X.hom (F i).hom) (fun i => testMap X (v i))
    (fun i => testMap_isPullback X (v i)) (fun i => D.eval X (s i))
  obtain ⟨r, hr, -⟩ := D.classifies T J hJ hfp
  refine ⟨r.left, Over.w r, fun i => ?_⟩
  have h : v i ≫ r = s i := by
    apply parameter_eval_injective D
    rw [Parameter.eval_comp, show D.eval X r = J from hr]
    exact he i
  exact congrArg (fun k : F i ⟶ D.base => k.left) h

theorem parameter_quasiCompact {X : Over S} [IsFinite X.hom] [LocallyOfFinitePresentation X.hom]
    (D : Parameter X) : QuasiCompact D.base.hom := ExtendsFieldPoints.quasiCompact (parameter_extends D)

end Langlands.AlgebraicGeometry.NormalizationModuli
