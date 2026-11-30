import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.EulerPoincare
import Langlands.Correspondence.Laumon.WeilRealizationOperations
import WeilConjectures.WeilSheaf.StalkExtensionByZero
import WeilConjectures.WeilSheaf.StalkIso

/-!
# Stalks of an extension by zero outside the open
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj CategoryTheory.Functor

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

section WeilComplex

variable {k₀ : Type u} [Field k₀] [Finite k₀] {l : ℕ} [Fact l.Prime] [Fact (ringChar k₀ ≠ l)]
  {U X : Scheme.{u}} [U.Over (Spec (CommRingCat.of k₀))] [X.Over (Spec (CommRingCat.of k₀))]
  (j : U ⟶ X) [IsOpenImmersion j] [QuasiCompact j] [j.IsOver (Spec (CommRingCat.of k₀))]

/-- The cohomology sheaf functors commute with extension by zero along a quasi-compact open
immersion: `𝓗ⁿ ∘ j_! ≅ j_! ∘ 𝓗ⁿ` on Weil complexes, `j_!` being exact. It is assembled, through
the fully faithful inclusion of Weil sheaves into pro-étale Weil sheaves, from the commutation
`Functor.mapDerivedCategoryHomologyFunctorIso` of the exact functor `j_!` with cohomology. -/
def weilHomologySheafExtensionByZeroNatIso (n : ℤ) :
    WeilComplex.extensionByZero (k₀ := k₀) (l := l) j ⋙ WeilComplex.homologySheaf n ≅
      WeilComplex.homologySheaf n ⋙ WeilSheaf.extensionByZero j :=
  ((WeilSheaf.objectProperty k₀ l X).fullyFaithfulι.whiskeringRight _).preimageIso
    (Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (ObjectProperty.liftFullSubcategoryCompιIso _ _ _ _) ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (ObjectProperty.liftFullSubcategoryCompιIso _ _ _ _) _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _
        ((ProEtaleWeilSheaf.extensionByZero k₀ l j).mapDerivedCategoryHomologyFunctorIso n).symm ≪≫
      (Functor.associator _ _ _).symm ≪≫
      Functor.isoWhiskerRight (ObjectProperty.liftFullSubcategoryCompιIso _ _ _ _).symm _ ≪≫
      Functor.associator _ _ _ ≪≫
      Functor.isoWhiskerLeft _ (ObjectProperty.liftFullSubcategoryCompιIso _ _ _ _).symm ≪≫
      (Functor.associator _ _ _).symm)

/-- The cohomology sheaves of the extension by zero of a Weil complex along a quasi-compact open
immersion are the extensions by zero of its cohomology sheaves: `𝓗ⁿ(j_! K) ≅ j_! 𝓗ⁿ(K)`. -/
def weilHomologySheafExtensionByZeroIso (K : WeilComplex k₀ l U) (n : ℤ) :
    (WeilComplex.homologySheaf n).obj ((WeilComplex.extensionByZero j).obj K) ≅
      (WeilSheaf.extensionByZero j).obj ((WeilComplex.homologySheaf n).obj K) :=
  eqToIso (Functor.comp_obj _ _ K).symm ≪≫ (weilHomologySheafExtensionByZeroNatIso j n).app K ≪≫
    eqToIso (Functor.comp_obj _ _ K)

/-- The geometric stalks of the cohomology sheaves of `j_! K` vanish at every point of `X` with
finite residue field (`X.finitePoints`) outside the image of `j`. -/
theorem subsingleton_stalk_homologySheaf_extensionByZero (K : WeilComplex k₀ l U) (n : ℤ)
    (x : X.finitePoints) (hx : x.1 ∉ Set.range j.base) :
    Subsingleton (((WeilComplex.homologySheaf n).obj
      ((WeilComplex.extensionByZero j).obj K)).stalk x).carrier :=
  have h := WeilSheaf.subsingleton_stalk_extensionByZero j ((WeilComplex.homologySheaf n).obj K) x hx
  @Equiv.subsingleton _ _ (WeilSheaf.stalkAtLinearEquivOfIso _ _
    (Scheme.Hom.geometricFiberPointOfFinitePoint_comp_geometricGaloisFrobenius_pow
      (X ↘ Spec (CommRingCat.of k₀)) x)
    (weilHomologySheafExtensionByZeroIso j K n)).toEquiv h

variable [LocallyOfFiniteType (X ↘ Spec (CommRingCat.of k₀))]
  [QuasiCompact (X ↘ Spec (CommRingCat.of k₀))] [QuasiSeparated (X ↘ Spec (CommRingCat.of k₀))]

/-- The geometric stalks of the cohomology sheaves of `Rj₀! K`, for a quasi-compact open
immersion `j`, vanish at every point of `X` with finite residue field outside the image of `j`;
as `X` is locally of finite type over `k₀`, these are the closed points of `X` outside the
open. -/
theorem subsingleton_stalk_homologySheaf_derivedLowerShriek (K : WeilComplex k₀ l U) (n : ℤ)
    (x : X.finitePoints) (hx : x.1 ∉ Set.range j.base) :
    Subsingleton (((WeilComplex.homologySheaf n).obj
      ((WeilComplex.derivedLowerShriek k₀ l j).obj K)).stalk x).carrier := by
  obtain ⟨e⟩ := WeilComplex.nonempty_derivedLowerShriek_iso_extensionByZero (k₀ := k₀) (l := l) j
  have h := subsingleton_stalk_homologySheaf_extensionByZero j K n x hx
  exact @Equiv.subsingleton _ _ (WeilSheaf.stalkAtLinearEquivOfIso _ _
    (Scheme.Hom.geometricFiberPointOfFinitePoint_comp_geometricGaloisFrobenius_pow
      (X ↘ Spec (CommRingCat.of k₀)) x)
    ((WeilComplex.homologySheaf n).mapIso (e.app K))).toEquiv h

end WeilComplex

section Realization

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]

/-- The inclusion of an open of a `k`-scheme of finite type is quasi-compact, the scheme being
noetherian. -/
instance quasiCompact_openOverHom_left (U : X.left.Opens) : QuasiCompact (openOverHom X U).left := by
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  have : IsNoetherian X.left := {}
  exact quasiCompact_of_noetherianSpace_source _

/-- **The stalks of an extension by zero vanish outside the open.** For an open `U` of `X` and
a bounded constructible complex `K` on `U`, the stalk at a point `z ∉ U` with finite residue field
(a closed point, `X` being of finite type over `k`) of every cohomology sheaf of the Weil
realization of `j_! K` is zero. -/
theorem stalkDimension_openImmersionLowerShriek_eq_zero (U : X.left.Opens)
    (K : Dᵇc(U)⟦Profinite.padicAlgClRingObj ℓ⟧) (i : ℤ) (z : X.left.finitePoints)
    (hz : z.1 ∉ U) :
    stalkDimension k ℓ X
      ((boundedConstructibleOpenImmersionLowerShriek (Profinite.padicAlgClRingObj ℓ) ℓ
        (openOverHom X U)).obj K) i z = 0 := by
  have : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
  have : QuasiCompact (X.left ↘ Spec (.of k)) := ‹QuasiCompact X.hom›
  have : IsSeparated (X.left ↘ Spec (.of k)) := ‹IsSeparated X.hom›
  have hx : z.1 ∉ Set.range (openOverHom X U).left.base := by
    change z.1 ∉ Set.range U.ι.base
    rwa [Scheme.Opens.range_ι]
  have h := subsingleton_stalk_homologySheaf_derivedLowerShriek (openOverHom X U).left
    ((weilRealization k ℓ (openOver X U)).obj K) i z hx
  let e := (WeilComplex.homologySheaf i).mapIso
    (eqToIso (Functor.comp_obj _ _ K).symm ≪≫
      (weilRealizationOpenImmersionIso ℓ (openOverHom X U)).app K ≪≫
      eqToIso (Functor.comp_obj _ _ K))
  have h' := @Equiv.subsingleton _ _ (WeilSheaf.stalkAtLinearEquivOfIso _ _
    (Scheme.Hom.geometricFiberPointOfFinitePoint_comp_geometricGaloisFrobenius_pow
      (X.left ↘ Spec (.of k)) z) e).toEquiv h
  have key : ∀ (M : Type (u + 1)) [AddCommGroup M] [Module (PadicAlgCl ℓ) M], Subsingleton M →
      Module.finrank (PadicAlgCl ℓ) M = 0 := fun _ _ _ _ ↦ Module.finrank_zero_of_subsingleton
  exact key _ h'

/-- The signed stalk rank of an extension by zero at a point with finite residue field (a closed
point) outside the open is zero. -/
theorem stalkRank_openImmersionLowerShriek_eq_zero (U : X.left.Opens)
    (K : Dᵇc(U)⟦Profinite.padicAlgClRingObj ℓ⟧) (z : X.left.finitePoints) (hz : z.1 ∉ U) :
    stalkRank k ℓ X
      ((boundedConstructibleOpenImmersionLowerShriek (Profinite.padicAlgClRingObj ℓ) ℓ
        (openOverHom X U)).obj K) z = 0 := by
  simp [stalkRank, stalkDimension_openImmersionLowerShriek_eq_zero k ℓ X U K _ z hz]

end Realization

end Langlands.Henniart.Laumon
