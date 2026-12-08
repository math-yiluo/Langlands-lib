import Langlands.Correspondence.Laumon.EndRingConstantExtension
import Langlands.Correspondence.Laumon.EndConstantExtensionModel
import Langlands.Correspondence.Laumon.LocalFourier
import Langlands.Correspondence.Laumon.FourierEndChartPullbacks
import Langlands.Correspondence.Laumon.FourierFiniteBaseChange
import Langlands.Correspondence.Laumon.InfinityMonodromyBaseChange

/-!
# The local Fourier product under an extension of the constants

For finite fields `k ⊆ k₁`, the coefficientwise maps of end rings and end fields give a map
`T₁ ×_{k₁} T₁' ⟶ T ×_k T'` of the products of end traits (`localFourierProductExtension`), over the
map of target traits and of source traits. Its square with the charts `T ×_k T' → T'` is
Cartesian, because the end trait over `k₁` is the base change of the end trait over `k`. The
map sends the pair of closed points over `k₁` to the pair over `k`, and the lift of this pair to
the strict special fibre over `k₁` to the lift over `k`, through the map of strict residue rings.

For every phase `φ` the map restricts to the opens `U_φ` (`LocalFourierPhase.extensionMap`); the
squares of these restrictions with the inclusions `U_φ ⊆ T ×_k T'` are Cartesian, they lie over the
map of source traits, and the coordinates of the phase over `k₁` followed by the change of
constants of the plane are the coordinates over `k` (`LocalFourierPhase.planeMap_extension`).
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

namespace Langlands.Henniart.Laumon

section Squares

/-- The restriction of a map of fibre products to the second factors is Cartesian over the
first factors when the square of the second factors is Cartesian. -/
theorem isPullback_pullbackMap_of_isPullback {X X₁ T T₁ E E₁ : Scheme.{u}} {f : X ⟶ T} {c : E ⟶ T}
    {f₁ : X₁ ⟶ T₁} {c₁ : E₁ ⟶ T₁} {g : X₁ ⟶ X} {t : T₁ ⟶ T} {cη : E₁ ⟶ E}
    (hg : f₁ ≫ t = g ≫ f) (hc : c₁ ≫ t = cη ≫ c) (hsq : IsPullback cη c₁ c t) :
    IsPullback (pullback.map f₁ c₁ f c g cη t hg hc) (pullback.fst f₁ c₁) (pullback.fst f c) g := by
  have hout : IsPullback (pullback.map f₁ c₁ f c g cη t hg hc ≫ pullback.snd f c)
      (pullback.fst f₁ c₁) c (g ≫ f) := by
    rw [pullback.lift_snd, ← hg]
    exact (IsPullback.of_hasPullback f₁ c₁).flip.paste_horiz hsq
  exact hout.of_right (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback f c).flip

end Squares

variable (k k₁ : Type u) [Field k] [Field k₁] [Algebra k k₁]

section Product

theorem endTraitBase_extension :
    Spec.map (CommRingCat.ofHom (endRingMap k k₁)) ≫ endTraitBase k =
      endTraitBase k₁ ≫ Spec.map (CommRingCat.ofHom (algebraMap k k₁)) :=
  specMap_comp_specMap_of_comp_eq (endRingMap_comp_endConstantHom k k₁)

/-- The map `T₁ ×_{k₁} T₁' ⟶ T ×_k T'` of the products of end traits. -/
def localFourierProductExtension : localFourierProduct k₁ ⟶ localFourierProduct k :=
  pullback.map _ _ _ _ (Spec.map (CommRingCat.ofHom (endRingMap k k₁)))
    (Spec.map (CommRingCat.ofHom (endRingMap k k₁)))
    (Spec.map (CommRingCat.ofHom (algebraMap k k₁)))
    (endTraitBase_extension k k₁).symm (endTraitBase_extension k k₁).symm

@[reassoc]
theorem localFourierProductExtension_chart :
    localFourierProductExtension k k₁ ≫ localFourierChart k =
      localFourierChart k₁ ≫ Spec.map (CommRingCat.ofHom (endRingMap k k₁)) :=
  pullback.lift_snd _ _ _

@[reassoc]
theorem localFourierProductExtension_source :
    localFourierProductExtension k k₁ ≫ localFourierSource k =
      localFourierSource k₁ ≫ Spec.map (CommRingCat.ofHom (endRingMap k k₁)) :=
  pullback.lift_fst _ _ _

/-- **The product over `k₁` is the base change of the product over `k` along the target
traits**: `T₁ ×_{k₁} T₁' = T ×_k T₁'`, as `T₁ = T ×_k k₁`. -/
theorem isPullback_localFourierProductExtension [Finite k] [Finite k₁] :
    IsPullback (localFourierProductExtension k k₁) (localFourierChart k₁) (localFourierChart k)
      (Spec.map (CommRingCat.ofHom (endRingMap k k₁))) := by
  have hout : IsPullback (localFourierProductExtension k k₁ ≫ localFourierSource k)
      (localFourierChart k₁) (endTraitBase k)
      (Spec.map (CommRingCat.ofHom (endRingMap k k₁)) ≫ endTraitBase k) := by
    rw [localFourierProductExtension_source, endTraitBase_extension]
    exact (IsPullback.of_hasPullback (endTraitBase k₁) (endTraitBase k₁)).paste_horiz
      (endTrait_isPullback k k₁)
  exact hout.of_right (localFourierProductExtension_chart k k₁)
    (IsPullback.of_hasPullback (endTraitBase k) (endTraitBase k))

theorem endClosedPoint_extension :
    endClosedPoint k₁ ≫ Spec.map (CommRingCat.ofHom (endRingMap k k₁)) =
      Spec.map (CommRingCat.ofHom (algebraMap k k₁)) ≫ endClosedPoint k :=
  specMap_comp_specMap_of_comp_eq (endResidue_comp_endRingMap k k₁)

theorem localFourierClosedPoint_extension :
    localFourierClosedPoint k₁ ≫ localFourierProductExtension k k₁ =
      Spec.map (CommRingCat.ofHom (algebraMap k k₁)) ≫ localFourierClosedPoint k := by
  apply pullback.hom_ext
  · rw [Category.assoc, Category.assoc, localFourierProductExtension_source]
    simp only [localFourierClosedPoint, localFourierSource, pullback.lift_fst_assoc,
      pullback.lift_fst]
    exact endClosedPoint_extension k k₁
  · rw [Category.assoc, Category.assoc, localFourierProductExtension_chart, ← Category.assoc,
      localFourierClosedPoint_chart, localFourierClosedPoint_chart, endClosedPoint_extension]

end Product

section Strict

variable {k k₁} {X X₁ : Scheme.{u}} {f : X ⟶ Spec (.of (endRing k))}
  {f₁ : X₁ ⟶ Spec (.of (endRing k₁))}
  (g : X₁ ⟶ X) (hg : g ≫ f = f₁ ≫ Spec.map (CommRingCat.ofHom (endRingMap k k₁)))

theorem strictResidueBase_extension :
    Spec.map (CommRingCat.ofHom (strictResidueMap k k₁)) ≫
        Spec.map (CommRingCat.ofHom (strictResidueBaseHom k)) =
      Spec.map (CommRingCat.ofHom (strictResidueBaseHom k₁)) ≫
        Spec.map (CommRingCat.ofHom (algebraMap k k₁)) :=
  specMap_comp_specMap_of_comp_eq (strictResidueMap_comp_strictResidueBaseHom k k₁)

/-- The lifts of rational points to the strict special fibres correspond under the map of
strict special fibres and the map of strict residue rings. -/
theorem rationalStrictChartPoint_extension (x₀ : Spec (.of k) ⟶ X)
    (hx₀ : x₀ ≫ f = Spec.map (CommRingCat.ofHom (endResidue k)))
    (x₀₁ : Spec (.of k₁) ⟶ X₁) (hx₀₁ : x₀₁ ≫ f₁ = Spec.map (CommRingCat.ofHom (endResidue k₁)))
    (hx : x₀₁ ≫ g = Spec.map (CommRingCat.ofHom (algebraMap k k₁)) ≫ x₀) :
    rationalStrictChartPoint x₀₁ hx₀₁ ≫ strictChartSpecialExtensionMap g hg =
      Spec.map (CommRingCat.ofHom (strictResidueMap k k₁)) ≫ rationalStrictChartPoint x₀ hx₀ := by
  apply pullback.hom_ext
  · simp only [Category.assoc, strictChartSpecialExtensionMap, pullback.lift_fst]
    simp only [rationalStrictChartPoint, pullback.lift_fst_assoc, pullback.lift_fst]
    apply pullback.hom_ext
    · simp only [Category.assoc, strictChartExtensionMap, pullback.lift_fst, pullback.lift_fst_assoc]
      rw [hx, ← Category.assoc, ← Category.assoc, strictResidueBase_extension]
    · simp only [Category.assoc, strictChartExtensionMap, pullback.lift_snd, pullback.lift_snd_assoc]
      exact strictTraitSpecialPoint_extension
  · simp only [Category.assoc, strictChartSpecialExtensionMap, pullback.lift_snd]
    simp only [rationalStrictChartPoint, pullback.lift_snd_assoc, pullback.lift_snd,
      Category.id_comp, Category.comp_id]

end Strict

section Galois

variable {k k₁}

theorem strictResidueGalois_extension (σ : Gal(endGenericClosure k/endField k))
    (σ₁ : Gal(endGenericClosure k₁/endField k₁))
    (h : ∀ x, endClosureMap k k₁ (σ x) = σ₁ (endClosureMap k k₁ x)) :
    Spec.map (CommRingCat.ofHom (strictResidueGalois (k := k₁) σ₁)) ≫
        Spec.map (CommRingCat.ofHom (strictResidueMap k k₁)) =
      Spec.map (CommRingCat.ofHom (strictResidueMap k k₁)) ≫
        Spec.map (CommRingCat.ofHom (strictResidueGalois (k := k) σ)) :=
  (specMap_comp_specMap_of_comp_eq (strictResidueMap_comp_strictResidueGalois σ σ₁ h)).symm

end Galois

section Punctured

theorem puncturedEndToTrait_extension (e : FourierEnd) :
    puncturedEndToTrait k₁ e ≫ Spec.map (CommRingCat.ofHom (endRingMap k k₁)) =
      Spec.map (CommRingCat.ofHom (endFieldMap k k₁)) ≫ puncturedEndToTrait k e :=
  specMap_comp_specMap_of_comp_eq (RingHom.ext fun x => coe_endRingMap k k₁ x)

/-- The punctured end trait over `k₁` is the base change of the punctured end trait over `k`:
both are the localization away from the uniformizer, which `endRingMap` preserves. -/
theorem isPullback_puncturedEndToTrait (e : FourierEnd) :
    IsPullback (Spec.map (CommRingCat.ofHom (endFieldMap k k₁))) (puncturedEndToTrait k₁ e)
      (puncturedEndToTrait k e) (Spec.map (CommRingCat.ofHom (endRingMap k k₁))) := by
  have : IsLocalization ((Submonoid.powers (endUniformizer k e)).map (endRingMap k k₁))
      (endField k₁) := by
    rw [Submonoid.map_powers, endRingMap_endUniformizer]
    exact isLocalization_away_endUniformizer k₁ e
  exact (isPullback_SpecMap_of_isPushout _ _ _ _
    (CommRingCat.isPushout_of_isLocalization (endRingMap k k₁) (endFieldMap k k₁)
      (RingHom.ext fun x => (coe_endRingMap k k₁ x).symm)
      (Submonoid.powers (endUniformizer k e)))).flip

end Punctured

section Phases

/-- The map `T₁ × η₁' ⟶ T × η'` of the opens with punctured target lies over the map of source
traits. -/
theorem bothPunctured_extension :
    (pullback.fst (localFourierChart k₁) (puncturedEndToTrait k₁ .dualInfinity) ≫
        localFourierSource k₁) ≫ Spec.map (CommRingCat.ofHom (endRingMap k k₁)) =
      pullback.map _ _ _ _ (localFourierProductExtension k k₁)
          (Spec.map (CommRingCat.ofHom (endFieldMap k k₁)))
          (Spec.map (CommRingCat.ofHom (endRingMap k k₁)))
          (localFourierProductExtension_chart k k₁).symm (puncturedEndToTrait_extension k k₁ _) ≫
        pullback.fst (localFourierChart k) (puncturedEndToTrait k .dualInfinity) ≫
          localFourierSource k := by
  rw [Category.assoc, ← localFourierProductExtension_source, pullback.lift_fst_assoc, Category.assoc]

/-- The restriction `U_φ,₁ ⟶ U_φ` of `localFourierProductExtension` to the opens of the phase. -/
def LocalFourierPhase.extensionMap : (φ : LocalFourierPhase) → φ.domain k₁ ⟶ φ.domain k
  | .zeroInfinity =>
      pullback.map _ _ _ _ (localFourierProductExtension k k₁)
        (Spec.map (CommRingCat.ofHom (endFieldMap k k₁)))
        (Spec.map (CommRingCat.ofHom (endRingMap k k₁)))
        (localFourierProductExtension_chart k k₁).symm (puncturedEndToTrait_extension k k₁ _)
  | .infinityZero =>
      pullback.map _ _ _ _ (localFourierProductExtension k k₁)
        (Spec.map (CommRingCat.ofHom (endFieldMap k k₁)))
        (Spec.map (CommRingCat.ofHom (endRingMap k k₁)))
        (localFourierProductExtension_source k k₁).symm (puncturedEndToTrait_extension k k₁ _)
  | .infinityInfinity =>
      pullback.map _ _ _ _
        (pullback.map _ _ _ _ (localFourierProductExtension k k₁)
          (Spec.map (CommRingCat.ofHom (endFieldMap k k₁)))
          (Spec.map (CommRingCat.ofHom (endRingMap k k₁)))
          (localFourierProductExtension_chart k k₁).symm (puncturedEndToTrait_extension k k₁ _))
        (Spec.map (CommRingCat.ofHom (endFieldMap k k₁)))
        (Spec.map (CommRingCat.ofHom (endRingMap k k₁)))
        (bothPunctured_extension k k₁) (puncturedEndToTrait_extension k k₁ _)

/-- The restriction of `localFourierProductExtension` to the opens of the phase is Cartesian over the
inclusions. -/
theorem LocalFourierPhase.isPullback_extensionMap [Finite k] [Finite k₁] (φ : LocalFourierPhase) :
    IsPullback (φ.extensionMap k k₁) (φ.inclusion k₁) (φ.inclusion k)
      (localFourierProductExtension k k₁) := by
  cases φ
  · exact isPullback_pullbackMap_of_isPullback (localFourierProductExtension_chart k k₁).symm
      (puncturedEndToTrait_extension k k₁ _) (isPullback_puncturedEndToTrait k k₁ _)
  · exact isPullback_pullbackMap_of_isPullback (localFourierProductExtension_source k k₁).symm
      (puncturedEndToTrait_extension k k₁ _) (isPullback_puncturedEndToTrait k k₁ _)
  · exact (isPullback_pullbackMap_of_isPullback (bothPunctured_extension k k₁)
      (puncturedEndToTrait_extension k k₁ _) (isPullback_puncturedEndToTrait k k₁ _)).paste_vert
      (isPullback_pullbackMap_of_isPullback (localFourierProductExtension_chart k k₁).symm
        (puncturedEndToTrait_extension k k₁ _) (isPullback_puncturedEndToTrait k k₁ _))

theorem LocalFourierPhase.extensionMap_inclusion (φ : LocalFourierPhase) :
    φ.extensionMap k k₁ ≫ φ.inclusion k = φ.inclusion k₁ ≫ localFourierProductExtension k k₁ := by
  cases φ
  · exact pullback.lift_fst _ _ _
  · exact pullback.lift_fst _ _ _
  · dsimp only [LocalFourierPhase.extensionMap, LocalFourierPhase.inclusion]
    rw [pullback.lift_fst_assoc, Category.assoc, pullback.lift_fst, Category.assoc]

/-- The restriction to the opens of the phase lies over the map of source traits. -/
theorem LocalFourierPhase.extensionMap_source (φ : LocalFourierPhase) :
    (φ.inclusion k₁ ≫ localFourierSource k₁) ≫ Spec.map (CommRingCat.ofHom (endRingMap k k₁)) =
      φ.extensionMap k k₁ ≫ φ.inclusion k ≫ localFourierSource k := by
  rw [Category.assoc, ← localFourierProductExtension_source, ← Category.assoc,
    ← LocalFourierPhase.extensionMap_inclusion k k₁ φ, Category.assoc]

@[reassoc]
theorem LocalFourierPhase.extensionMap_zeroInfinity_fst :
    LocalFourierPhase.extensionMap k k₁ .zeroInfinity ≫
        pullback.fst (localFourierChart k) (puncturedEndToTrait k .dualInfinity) =
      pullback.fst (localFourierChart k₁) (puncturedEndToTrait k₁ .dualInfinity) ≫
        localFourierProductExtension k k₁ :=
  pullback.lift_fst _ _ _

@[reassoc]
theorem LocalFourierPhase.extensionMap_zeroInfinity_snd :
    LocalFourierPhase.extensionMap k k₁ .zeroInfinity ≫
        pullback.snd (localFourierChart k) (puncturedEndToTrait k .dualInfinity) =
      pullback.snd (localFourierChart k₁) (puncturedEndToTrait k₁ .dualInfinity) ≫
        Spec.map (CommRingCat.ofHom (endFieldMap k k₁)) :=
  pullback.lift_snd _ _ _

@[reassoc]
theorem LocalFourierPhase.extensionMap_infinityZero_fst :
    LocalFourierPhase.extensionMap k k₁ .infinityZero ≫
        pullback.fst (localFourierSource k) (puncturedEndToTrait k .infinity) =
      pullback.fst (localFourierSource k₁) (puncturedEndToTrait k₁ .infinity) ≫
        localFourierProductExtension k k₁ :=
  pullback.lift_fst _ _ _

@[reassoc]
theorem LocalFourierPhase.extensionMap_infinityZero_snd :
    LocalFourierPhase.extensionMap k k₁ .infinityZero ≫
        pullback.snd (localFourierSource k) (puncturedEndToTrait k .infinity) =
      pullback.snd (localFourierSource k₁) (puncturedEndToTrait k₁ .infinity) ≫
        Spec.map (CommRingCat.ofHom (endFieldMap k k₁)) :=
  pullback.lift_snd _ _ _

@[reassoc]
theorem LocalFourierPhase.extensionMap_infinityInfinity_fst :
    LocalFourierPhase.extensionMap k k₁ .infinityInfinity ≫
        pullback.fst (pullback.fst (localFourierChart k) (puncturedEndToTrait k .dualInfinity) ≫
          localFourierSource k) (puncturedEndToTrait k .infinity) =
      pullback.fst (pullback.fst (localFourierChart k₁) (puncturedEndToTrait k₁ .dualInfinity) ≫
          localFourierSource k₁) (puncturedEndToTrait k₁ .infinity) ≫
        LocalFourierPhase.extensionMap k k₁ .zeroInfinity :=
  pullback.lift_fst _ _ _

@[reassoc]
theorem LocalFourierPhase.extensionMap_infinityInfinity_snd :
    LocalFourierPhase.extensionMap k k₁ .infinityInfinity ≫
        pullback.snd (pullback.fst (localFourierChart k) (puncturedEndToTrait k .dualInfinity) ≫
          localFourierSource k) (puncturedEndToTrait k .infinity) =
      pullback.snd (pullback.fst (localFourierChart k₁) (puncturedEndToTrait k₁ .dualInfinity) ≫
          localFourierSource k₁) (puncturedEndToTrait k₁ .infinity) ≫
        Spec.map (CommRingCat.ofHom (endFieldMap k k₁)) :=
  pullback.lift_snd _ _ _

end Phases

section Plane

/-- The chart maps of the end traits commute with the change of constants of the line. -/
@[reassoc]
theorem endTraitToChart_extension (e : FourierEnd) :
    endTraitToChart k₁ e ≫ lineBaseChange k k₁ =
      Spec.map (CommRingCat.ofHom (endRingMap k k₁)) ≫ endTraitToChart k e := by
  apply AffineSpace.hom_ext
  · rw [Category.assoc, Category.assoc, lineBaseChange, AffineSpace.map_over,
      endTraitToChart_over, ← Category.assoc, endTraitToChart_over]
    exact (endTraitBase_extension k k₁).symm
  · intro i
    rw [Scheme.Hom.comp_appTop, Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      CommRingCat.comp_apply]
    change (endTraitToChart k₁ e).appTop ((lineBaseChange k k₁).appTop (lineCoordinate k)) =
      (Spec.map (CommRingCat.ofHom (endRingMap k k₁))).appTop
        ((endTraitToChart k e).appTop (lineCoordinate k))
    rw [lineBaseChange_appTop_lineCoordinate, endTraitToChart_appTop_lineCoordinate,
      endTraitToChart_appTop_lineCoordinate, ← CommRingCat.comp_apply,
      ← Scheme.ΓSpecIso_inv_naturality, CommRingCat.comp_apply]
    exact congrArg _ (endRingMap_endUniformizer k k₁ e).symm

/-- `puncturedEndToLine_comp_fourierLineBaseChange` with the base change of the line typed as a
morphism of affine lines. -/
@[reassoc]
theorem puncturedEndToLine_extension (e : FourierEnd) :
    puncturedEndToLine k₁ e ≫ lineBaseChange k k₁ =
      Spec.map (CommRingCat.ofHom (endFieldMap k k₁)) ≫ puncturedEndToLine k e :=
  puncturedEndToLine_comp_fourierLineBaseChange k k₁ e

@[reassoc]
theorem fourierPlaneBaseChange_fst' :
    fourierPlaneBaseChange k k₁ ≫ affinePlane.fst k = affinePlane.fst k₁ ≫ lineBaseChange k k₁ :=
  fourierPlaneBaseChange_fst k k₁

@[reassoc]
theorem fourierPlaneBaseChange_snd' :
    fourierPlaneBaseChange k k₁ ≫ affinePlane.snd k = affinePlane.snd k₁ ≫ lineBaseChange k k₁ :=
  fourierPlaneBaseChange_snd k k₁

omit [Field k] [Field k₁] [Algebra k k₁] in
/-- A component of a square of maps to products, from the components of its sides. -/
theorem comp_comp_eq_of_components {U₁ U P₁ P Q₁ Q : Scheme.{u}} {pm₁ : U₁ ⟶ P₁} {B : P₁ ⟶ P}
    {c : P ⟶ Q} {c₁ : P₁ ⟶ Q₁} {b : Q₁ ⟶ Q} {E : U₁ ⟶ U} {pm : U ⟶ P} {x₁ : U₁ ⟶ Q₁}
    {x : U ⟶ Q} (hB : B ≫ c = c₁ ≫ b) (h₁ : pm₁ ≫ c₁ = x₁) (h : pm ≫ c = x)
    (hx : x₁ ≫ b = E ≫ x) : (pm₁ ≫ B) ≫ c = (E ≫ pm) ≫ c := by
  rw [Category.assoc, hB, ← Category.assoc, h₁, hx, Category.assoc, h]

omit [Algebra k k₁] in
theorem affinePlane_hom_ext {X : Scheme.{u}} {a b : X ⟶ affinePlane k}
    (h₁ : a ≫ affinePlane.fst k = b ≫ affinePlane.fst k)
    (h₂ : a ≫ affinePlane.snd k = b ≫ affinePlane.snd k) : a = b :=
  pullback.hom_ext h₁ h₂

omit [Algebra k k₁] in
@[reassoc]
theorem LocalFourierPhase.planeMap_zeroInfinity_fst :
    (LocalFourierPhase.planeMap k .zeroInfinity : _ ⟶ affinePlane k) ≫ affinePlane.fst k =
      pullback.fst (localFourierChart k) (puncturedEndToTrait k .dualInfinity) ≫
        localFourierSource k ≫ endTraitToChart k .zero :=
  pullback.lift_fst _ _ _

omit [Algebra k k₁] in
@[reassoc]
theorem LocalFourierPhase.planeMap_zeroInfinity_snd :
    (LocalFourierPhase.planeMap k .zeroInfinity : _ ⟶ affinePlane k) ≫ affinePlane.snd k =
      pullback.snd (localFourierChart k) (puncturedEndToTrait k .dualInfinity) ≫
        puncturedEndToLine k .dualInfinity :=
  pullback.lift_snd _ _ _

omit [Algebra k k₁] in
@[reassoc]
theorem LocalFourierPhase.planeMap_infinityZero_fst :
    (LocalFourierPhase.planeMap k .infinityZero : _ ⟶ affinePlane k) ≫ affinePlane.fst k =
      pullback.snd (localFourierSource k) (puncturedEndToTrait k .infinity) ≫
        puncturedEndToLine k .infinity :=
  pullback.lift_fst _ _ _

omit [Algebra k k₁] in
@[reassoc]
theorem LocalFourierPhase.planeMap_infinityZero_snd :
    (LocalFourierPhase.planeMap k .infinityZero : _ ⟶ affinePlane k) ≫ affinePlane.snd k =
      pullback.fst (localFourierSource k) (puncturedEndToTrait k .infinity) ≫
        localFourierChart k ≫ endTraitToChart k .dualZero :=
  pullback.lift_snd _ _ _

omit [Algebra k k₁] in
@[reassoc]
theorem LocalFourierPhase.planeMap_infinityInfinity_fst :
    (LocalFourierPhase.planeMap k .infinityInfinity : _ ⟶ affinePlane k) ≫ affinePlane.fst k =
      pullback.snd (pullback.fst (localFourierChart k) (puncturedEndToTrait k .dualInfinity) ≫
          localFourierSource k) (puncturedEndToTrait k .infinity) ≫
        puncturedEndToLine k .infinity :=
  pullback.lift_fst _ _ _

omit [Algebra k k₁] in
@[reassoc]
theorem LocalFourierPhase.planeMap_infinityInfinity_snd :
    (LocalFourierPhase.planeMap k .infinityInfinity : _ ⟶ affinePlane k) ≫ affinePlane.snd k =
      pullback.fst (pullback.fst (localFourierChart k) (puncturedEndToTrait k .dualInfinity) ≫
          localFourierSource k) (puncturedEndToTrait k .infinity) ≫
        pullback.snd (localFourierChart k) (puncturedEndToTrait k .dualInfinity) ≫
          puncturedEndToLine k .dualInfinity :=
  pullback.lift_snd _ _ _

/-- The coordinates of a phase over `k₁`, followed by the change of constants of the plane, are
the restriction to the opens of the phase followed by the coordinates over `k`. -/
theorem LocalFourierPhase.planeMap_extension (φ : LocalFourierPhase) :
    (φ.planeMap k₁ : _ ⟶ affinePlane k₁) ≫ fourierPlaneBaseChange k k₁ =
      φ.extensionMap k k₁ ≫ (φ.planeMap k : _ ⟶ affinePlane k) := by
  cases φ
  · apply affinePlane_hom_ext
    · exact comp_comp_eq_of_components (fourierPlaneBaseChange_fst' k k₁)
        (LocalFourierPhase.planeMap_zeroInfinity_fst k₁)
        (LocalFourierPhase.planeMap_zeroInfinity_fst k) (by
          simp only [Category.assoc, endTraitToChart_extension,
            LocalFourierPhase.extensionMap_zeroInfinity_fst_assoc,
            localFourierProductExtension_source_assoc])
    · exact comp_comp_eq_of_components (fourierPlaneBaseChange_snd' k k₁)
        (LocalFourierPhase.planeMap_zeroInfinity_snd k₁)
        (LocalFourierPhase.planeMap_zeroInfinity_snd k) (by
          simp only [Category.assoc, puncturedEndToLine_extension,
            LocalFourierPhase.extensionMap_zeroInfinity_snd_assoc])
  · apply affinePlane_hom_ext
    · exact comp_comp_eq_of_components (fourierPlaneBaseChange_fst' k k₁)
        (LocalFourierPhase.planeMap_infinityZero_fst k₁)
        (LocalFourierPhase.planeMap_infinityZero_fst k) (by
          simp only [Category.assoc, puncturedEndToLine_extension,
            LocalFourierPhase.extensionMap_infinityZero_snd_assoc])
    · exact comp_comp_eq_of_components (fourierPlaneBaseChange_snd' k k₁)
        (LocalFourierPhase.planeMap_infinityZero_snd k₁)
        (LocalFourierPhase.planeMap_infinityZero_snd k) (by
          simp only [Category.assoc, endTraitToChart_extension,
            LocalFourierPhase.extensionMap_infinityZero_fst_assoc,
            localFourierProductExtension_chart_assoc])
  · apply affinePlane_hom_ext
    · exact comp_comp_eq_of_components (fourierPlaneBaseChange_fst' k k₁)
        (LocalFourierPhase.planeMap_infinityInfinity_fst k₁)
        (LocalFourierPhase.planeMap_infinityInfinity_fst k) (by
          simp only [Category.assoc, puncturedEndToLine_extension,
            LocalFourierPhase.extensionMap_infinityInfinity_snd_assoc])
    · exact comp_comp_eq_of_components (fourierPlaneBaseChange_snd' k k₁)
        (LocalFourierPhase.planeMap_infinityInfinity_snd k₁)
        (LocalFourierPhase.planeMap_infinityInfinity_snd k) (by
          simp only [Category.assoc, puncturedEndToLine_extension,
            LocalFourierPhase.extensionMap_infinityInfinity_fst_assoc,
            LocalFourierPhase.extensionMap_zeroInfinity_snd_assoc])

end Plane

end Langlands.Henniart.Laumon
