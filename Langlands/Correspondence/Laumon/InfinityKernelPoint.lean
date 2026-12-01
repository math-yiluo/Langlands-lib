import Langlands.Correspondence.Laumon.FourierFibreProof
import Langlands.Correspondence.Laumon.ArtinSchreierCharacter
import Langlands.Correspondence.Laumon.EndBaseChange
import Langlands.Correspondence.Laumon.FourierRanks

/-!
# The Fourier kernel `Lψ(a x)` on the punctured end trait at `∞`

The punctured henselian trait at `∞` is `η_∞ = Spec (endField k)`, `t = 1/x`, where
`endField k` is the relative separable algebraic closure of `k(t)` inside `k((t))`. On `η_∞` the
function `a x` is the element `a t⁻¹` of `endField k`, whose image in the completion `k((t))` is
the Laurent series `a/t`. This module records

* points `Spec R ⟶ 𝔸¹_k` given by a coordinate (`lineSpecPoint`), and how they behave under
  base change, the Artin–Schreier map and the translations;
* that `η_∞ ⟶ 𝔸¹_k` followed by `x ↦ a x` is the point `a t⁻¹`
  (`puncturedEndToLine_comp_homOfVector_linearFunction`);
* a root `u₀` of `u^q − u = a t⁻¹` in the separable closure `endGenericClosure k` of the end
  field, moved by `τ ∈ Gal(k((t))^sep/k((t)))`, through `completionRestriction k`, by the
  Artin–Schreier translation `a_τ` of `u^q − u = a/t` (`exists_endGenericClosure_artinSchreierRoot`);
* that the condensed model of the pullback of `Lψ(a x)` to `η_∞` is the pullback of the
  Artin–Schreier sheaf `L_ψ` along `η_∞ → 𝔸¹_k`, `x ↦ a x`, which is the point `a t⁻¹`
  (`nonempty_infinityEndSheaf_fourierFibreKernel_iso`).
-/

noncomputable section

set_option quotPrecheck false

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry AlgebraicGeometry.ProEtale
open scoped CategoryTheory.Obj AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

-- Two global instances of weil-conjectures are not the ones its six operations are stated with:
-- the monoidal structure `sfbRegularAbMonoidal` on abelian sheaves and the derived category
-- instance `CompletedCoefficientPushforward.hasDerived`.
attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

section Point

variable {k : Type u} [Field k] {R : Type u} [CommRing R]

set_option hygiene false in
local notation "𝔸" => AffineSpace PUnit.{u + 1} (Spec (CommRingCat.of k))

/-- Global sections of `Spec` of a ring map, read through `Γ(Spec R, ⊤) ≅ R`. -/
theorem specMap_appTop_ΓSpecIso_inv_apply {R' : Type u} [CommRing R'] (g : R →+* R') (x : R) :
    (Spec.map (CommRingCat.ofHom g)).appTop ((Scheme.ΓSpecIso (.of R)).inv x) =
      (Scheme.ΓSpecIso (.of R')).inv (g x) :=
  (congrArg (fun φ => φ.hom x) (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom g))).symm

variable (k) in
/-- The point of `𝔸¹_k` over `Spec R` with coordinate `r ∈ R`, where `Spec R` lies over `Spec k`
through `φ : k →+* R`. -/
def lineSpecPoint (φ : k →+* R) (r : R) : Spec (.of R) ⟶ 𝔸 :=
  AffineSpace.homOfVector (Spec.map (CommRingCat.ofHom φ))
    fun _ ↦ (Scheme.ΓSpecIso (.of R)).inv r

@[reassoc]
theorem lineSpecPoint_over (φ : k →+* R) (r : R) :
    lineSpecPoint k φ r ≫ 𝔸 ↘ Spec (.of k) = Spec.map (CommRingCat.ofHom φ) :=
  AffineSpace.homOfVector_over _ _

theorem lineSpecPoint_appTop_coord (φ : k →+* R) (r : R) (i : PUnit.{u + 1}) :
    (lineSpecPoint k φ r).appTop (AffineSpace.coord _ i) = (Scheme.ΓSpecIso (.of R)).inv r :=
  AffineSpace.homOfVector_appTop_coord _ _ _

/-- A morphism `Spec R ⟶ 𝔸¹_k` is the point given by its structure map and its coordinate. -/
theorem eq_lineSpecPoint {f : Spec (.of R) ⟶ 𝔸} {φ : k →+* R} {r : R}
    (h₁ : f ≫ 𝔸 ↘ Spec (.of k) = Spec.map (CommRingCat.ofHom φ))
    (h₂ : f.appTop (AffineSpace.coord _ PUnit.unit) = (Scheme.ΓSpecIso (.of R)).inv r) :
    f = lineSpecPoint k φ r :=
  AffineSpace.hom_ext (h₁.trans (lineSpecPoint_over φ r).symm)
    fun i ↦ h₂.trans (lineSpecPoint_appTop_coord φ r i).symm

/-- Points are natural in the ring. -/
theorem specMap_comp_lineSpecPoint {R' : Type u} [CommRing R'] (g : R →+* R') (φ : k →+* R)
    (r : R) :
    Spec.map (CommRingCat.ofHom g) ≫ lineSpecPoint k φ r = lineSpecPoint k (g.comp φ) (g r) := by
  refine eq_lineSpecPoint ?_ ?_
  · rw [Category.assoc, lineSpecPoint_over, ← Spec.map_comp, ← CommRingCat.ofHom_comp]
  · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, lineSpecPoint_appTop_coord,
      specMap_appTop_ΓSpecIso_inv_apply]

/-- The Artin–Schreier map sends the point `r` to the point `r^m − r`. -/
theorem lineSpecPoint_comp_artinSchreierMap (φ : k →+* R) (r : R) (m : ℕ) :
    lineSpecPoint k φ r ≫ AffineSpace.artinSchreierMap PUnit.{u + 1} (Spec (.of k)) m =
      lineSpecPoint k φ (r ^ m - r) := by
  refine eq_lineSpecPoint ?_ ?_
  · rw [Category.assoc, AffineSpace.artinSchreierMap_over, lineSpecPoint_over]
  · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.artinSchreierMap_appTop_coord,
      map_sub, map_pow, lineSpecPoint_appTop_coord, map_sub, map_pow]

/-- The translation `τ_c` sends the point `r` to the point `r + φ c`. -/
theorem lineSpecPoint_comp_artinSchreierTranslation (φ : k →+* R) (r : R) (c : k) :
    lineSpecPoint k φ r ≫ Etale.artinSchreierTranslation k c = lineSpecPoint k φ (r + φ c) := by
  refine eq_lineSpecPoint ?_ ?_
  · rw [Category.assoc, Etale.artinSchreierTranslation, AffineSpace.translation_over,
      lineSpecPoint_over]
  · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply,
      Etale.artinSchreierTranslation_appTop_coord, map_add, lineSpecPoint_appTop_coord,
      ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop, lineSpecPoint_over,
      specMap_appTop_ΓSpecIso_inv_apply, map_add]

end Point

section EndPoint

variable (k : Type u) [Field k]

/-- The constants `k →+* endField k` of the end field. -/
abbrev endFieldConstants : k →+* endField k :=
  (endRing k).subtype.comp (endConstantHom k)

/-- The function `a x` on the punctured end trait at `∞`: `a t⁻¹`, as a point of `𝔸¹_k`. -/
theorem puncturedEndToLine_comp_homOfVector_linearFunction (a : k) :
    puncturedEndToLine k .infinity ≫
        AffineSpace.homOfVector (affineLine k ↘ Spec (.of k)) (fun _ ↦ linearFunction k a) =
      lineSpecPoint k (endFieldConstants k)
        (endFieldConstants k a * endLineCoordinate k .infinity) := by
  refine eq_lineSpecPoint ?_ ?_
  · rw [Category.assoc, AffineSpace.homOfVector_over, puncturedEndToLine_comp_over]
  · rw [Scheme.Hom.comp_appTop, CommRingCat.comp_apply, AffineSpace.homOfVector_appTop_coord,
      linearFunction, map_mul, ← CommRingCat.comp_apply, ← Scheme.Hom.comp_appTop,
      puncturedEndToLine_comp_over, puncturedEndToLine_appTop_coord,
      specMap_appTop_ΓSpecIso_inv_apply, map_mul]

/-- The function `a t⁻¹` of the end field at `∞` is the Laurent series `a/t`. -/
theorem coe_endFieldConstants_mul_endLineCoordinate (a : k) :
    ((endFieldConstants k a * endLineCoordinate k .infinity : endField k) : LaurentSeries k) =
      HahnSeries.single (-1) a := by
  have ht : ((endLineCoordinate k .infinity : endField k) : LaurentSeries k) =
      HahnSeries.single (-1) 1 := by
    rw [endLineCoordinate, show FourierEnd.coordinateExponent .infinity = -1 from rfl,
      zpow_neg_one, IntermediateField.coe_inv, coe_endUniformizer_laurentSeries,
      HahnSeries.inv_single, inv_one]
  rw [IntermediateField.coe_mul, ht, coe_endConstant, HahnSeries.C_apply,
    HahnSeries.single_mul_single, zero_add, mul_one]

variable [Fintype k]

/-- **A root of `u^q − u = a/t` over the end field at `∞`.** There is `u₀` in the separable
generic closure with `u₀^q − u₀ = a t⁻¹`, and every `τ ∈ Gal(k((t))^sep/k((t)))` moves it, through
`completionRestriction k`, by the Artin–Schreier translation `a_τ` of
`artinSchreierTranslation k k a τ`. -/
theorem exists_endGenericClosure_artinSchreierRoot (a : k) :
    ∃ u₀ : endGenericClosure k,
      u₀ ^ Fintype.card k - u₀ = algebraMap (endField k) (endGenericClosure k)
        (endFieldConstants k a * endLineCoordinate k .infinity) ∧
      ∀ τ, completionRestriction k τ u₀ = u₀ + algebraMap (endField k) (endGenericClosure k)
        (endFieldConstants k (artinSchreierTranslation k k a τ)) := by
  have : IsSepClosed (endGenericClosure k) := IsSepClosure.sep_closed (endField k)
  obtain ⟨u₀, hu₀⟩ := Langlands.FieldTheory.exists_pow_card_sub_eq
    ((algebraMap (endField k) (endGenericClosure k)).comp (endFieldConstants k))
    (algebraMap (endField k) (endGenericClosure k)
      (endFieldConstants k a * endLineCoordinate k .infinity))
  rw [Nat.card_eq_fintype_card] at hu₀
  refine ⟨u₀, hu₀, fun τ => ?_⟩
  have hx : (u₀ : SeparableClosure (LaurentSeries k)) ^ Nat.card k - u₀ =
      algebraMap (LaurentSeries k) (SeparableClosure (LaurentSeries k))
        (HahnSeries.single (-1) a) := by
    have h := congrArg (fun z : endGenericClosure k => (z : SeparableClosure (LaurentSeries k)))
      hu₀
    rw [AddSubgroupClass.coe_sub, SubmonoidClass.coe_pow,
      IntermediateField.coe_algebraMap_apply] at h
    rw [Nat.card_eq_fintype_card, h, ← coe_endFieldConstants_mul_endLineCoordinate k a]
    rfl
  have hτ := apply_eq_add_artinSchreierTranslation k k hx τ
  apply Subtype.val_injective
  change algebraMap (endGenericClosure k) (SeparableClosure (LaurentSeries k))
      ((AlgEquiv.restrictNormal (AlgEquiv.restrictScalars (endField k) τ)
        (endGenericClosure k)) u₀) = _
  rw [AlgEquiv.restrictNormal_commutes, AlgEquiv.restrictScalars_apply]
  change τ (u₀ : SeparableClosure (LaurentSeries k)) = _
  rw [hτ, IntermediateField.coe_add, IntermediateField.coe_algebraMap_apply,
    artinSchreierConstMap_apply, Algebra.algebraMap_self, RingHom.id_apply]
  congr 1
  change _ = algebraMap (LaurentSeries k) (SeparableClosure (LaurentSeries k))
    ((endFieldConstants k (artinSchreierTranslation k k a τ) : endField k) : LaurentSeries k)
  rw [coe_endConstant]

end EndPoint

section Kernel

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

set_option hygiene false in
local notation "Λ" => Profinite.padicAlgClRingObj.{u} ℓ

/-- The condensed model of the cohomology sheaf `𝓗⁰` of the Fourier fibre kernel `Lψ(a x)` on
`𝔸¹_k` is the Artin–Schreier sheaf of the function `a x`: the pullback of `L_ψ` along
`x ↦ a x`. -/
theorem nonempty_curveCohomologySheaf_fourierFibreKernel_iso (ψ : AddChar k (PadicAlgCl ℓ))
    (a : k) :
    Nonempty ((adicSheafEquivCondensedMod ℓ (affineLine k)).functor.obj
        (curveCohomologySheaf ℓ (fourierLine k).left (fourierFibreKernel k ℓ ψ a) 0) ≅
      (CondensedRing.upperStar Λ (AffineSpace.homOfVector (n := PUnit.{u + 1})
          (affineLine k ↘ Spec (.of k)) fun _ ↦ linearFunction k a)).obj
        (condensedArtinSchreierSheaf Λ k (condensedFourierCharacter k ℓ ψ))) := by
  obtain ⟨e⟩ := nonempty_fourierFibreKernel_obj_iso k ℓ ψ a
  let e₁ := (DerivedCategory.homologyFunctor _ 0).mapIso e ≪≫
    (DerivedCategory.singleFunctorCompHomologyFunctorIso _ 0).app _
  let X := (DerivedCategory.homologyFunctor _ 0).obj (fourierFibreKernel k ℓ ψ a).obj
  exact ⟨(adicSheafEquivCondensedMod ℓ (affineLine k)).counitIso.app X ≪≫ e₁⟩

omit [Fintype k] [Fact (ringChar k ≠ ℓ)] in
/-- `f^* g^* M ≅ (f ≫ g)^* M` for the pullbacks of condensed module objects over `ℚ̄_ℓ`, an
instance of `CondensedRing.upperStarComp` stated for arbitrary morphisms so that it is applied
to concrete ones without unfolding the pullbacks. -/
theorem nonempty_upperStar_comp_obj_iso {X Y Z : Scheme.{u}} (f : X ⟶ Y) (g : Y ⟶ Z)
    (M : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Z) Ab.{u + 1}) (condensedRingObj Λ Z)) :
    Nonempty ((CondensedRing.upperStar Λ f).obj ((CondensedRing.upperStar Λ g).obj M) ≅
      (CondensedRing.upperStar Λ (f ≫ g)).obj M) :=
  ⟨((CondensedRing.upperStarComp Λ f g).app M).symm⟩

omit [Fintype k] [Fact (ringChar k ≠ ℓ)] in
/-- The condensed model of the pullback `infinityEndSheaf k ℓ K 0` of `𝓗⁰K` to the punctured end
trait at `∞` is the pullback of the condensed model of `𝓗⁰K`. -/
theorem nonempty_infinityEndSheaf_iso_upperStar
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧) :
    Nonempty ((adicSheafEquivCondensedMod ℓ (puncturedEnd k .infinity)).functor.obj
        (infinityEndSheaf k ℓ K 0) ≅
      (CondensedRing.upperStar Λ (puncturedEndToLine k .infinity)).obj
        ((adicSheafEquivCondensedMod ℓ (affineLine k)).functor.obj
          (curveCohomologySheaf ℓ (fourierLine k).left K 0))) :=
  ⟨(adicUpperStarCompCondensedModIso ℓ (puncturedEndToLine k .infinity)).app _⟩

omit [Fintype k] [Fact (ringChar k ≠ ℓ)] in
/-- If the condensed model of `𝓗⁰K` is a pullback `g^* M`, then the condensed model of its
pullback to the punctured end trait at `∞` is `(η_∞ → 𝔸¹ → Z)^* M`. -/
theorem nonempty_infinityEndSheaf_iso_upperStar_comp
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    {Z : Scheme.{u}} (g : affineLine k ⟶ Z)
    (M : CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology Z) Ab.{u + 1}) (condensedRingObj Λ Z))
    (eB : (adicSheafEquivCondensedMod ℓ (affineLine k)).functor.obj
        (curveCohomologySheaf ℓ (fourierLine k).left K 0) ≅ (CondensedRing.upperStar Λ g).obj M) :
    Nonempty ((adicSheafEquivCondensedMod ℓ (puncturedEnd k .infinity)).functor.obj
        (infinityEndSheaf k ℓ K 0) ≅
      (CondensedRing.upperStar Λ (puncturedEndToLine k .infinity ≫ g)).obj M) := by
  obtain ⟨eA⟩ := nonempty_infinityEndSheaf_iso_upperStar k ℓ K
  obtain ⟨eC⟩ := nonempty_upperStar_comp_obj_iso ℓ (puncturedEndToLine k .infinity) g M
  exact ⟨eA ≪≫ (CondensedRing.upperStar Λ (puncturedEndToLine k .infinity)).mapIso eB ≪≫ eC⟩

/-- The condensed model of the pullback of `Lψ(a x)` to the punctured end trait at `∞` is the
pullback of the Artin–Schreier sheaf `L_ψ` along `η_∞ → 𝔸¹_k → 𝔸¹_k`, `x ↦ a x`, that is, along
the point `a t⁻¹` of `𝔸¹_k` (`puncturedEndToLine_comp_homOfVector_linearFunction`). -/
theorem nonempty_infinityEndSheaf_fourierFibreKernel_iso (ψ : AddChar k (PadicAlgCl ℓ)) (a : k) :
    Nonempty ((adicSheafEquivCondensedMod ℓ (puncturedEnd k .infinity)).functor.obj
        (infinityEndSheaf k ℓ (fourierFibreKernel k ℓ ψ a) 0) ≅
      (CondensedRing.upperStar Λ (puncturedEndToLine k .infinity ≫
        AffineSpace.homOfVector (n := PUnit.{u + 1}) (affineLine k ↘ Spec (.of k))
          fun _ ↦ linearFunction k a)).obj
        (condensedArtinSchreierSheaf Λ k (condensedFourierCharacter k ℓ ψ))) := by
  obtain ⟨eB⟩ := nonempty_curveCohomologySheaf_fourierFibreKernel_iso k ℓ ψ a
  exact nonempty_infinityEndSheaf_iso_upperStar_comp k ℓ _ _ _ eB

end Kernel

end Langlands.Henniart.Laumon
