import Langlands.Correspondence.Laumon.AffineLineCompactCohomology
import WeilConjectures.WeilSheaf.FourierInversion.Vanishing
import WeilConjectures.WeilSheaf.FourierInversion.ConvolutionKernel
import WeilConjectures.WeilSheaf.CondensedModelCompactSupport
import WeilConjectures.WeilSheaf.VerdierDualLocalization
import WeilConjectures.WeilSheaf.Bidual
import WeilConjectures.WeilSheaf.UpperStarId
import Langlands.Correspondence.Laumon.GeometricFiberVanishing
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.LocallyFreeTensor
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.LocallyFreeConstructible
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructibleStratum
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.BaseChangeTheorems.LowerShriek.CompactlySupported
import WeilConjectures.AlgebraicGeometry.CondensedArtinSchreierLisse

/-!
# The compactly supported cohomology of a nontrivial Artin–Schreier line

This module proves `ArtinSchreierLineCompactCohomologyVanishingReductionStatement` of the module
`AffineLineCompactCohomology` (theorem `artinSchreierLineCompactCohomologyVanishingReduction`): the
comparison `ArithmeticArtinSchreierWeilComparisonStatement` of the arithmetic Artin–Schreier lines
with the Weil Artin–Schreier sheaves implies `RΓ_c(A_k̄, Lψ(x)) = 0` for `ψ ≠ 1` (Laumon 1987,
(1.1.3.4), p. 139; SGA 4½, *Sommes trig.* Théorème 2.7*).

* `isZero_weil_derivedLowerShriek_weilLine`: the Weil-complex vanishing of weil-conjectures
  (`WeilComplex.isZero_derivedLowerShriek_tensorLisse_artinSchreierOf_upperStar`) for the
  trivial line bundle `𝔸¹ ⟶ Spec k`.
* `nonempty_weilLine_iso`: the sheaf appearing there is the Weil sheaf `artinSchreier ψ 1`.
* `artinSchreierLineCompactCohomologyVanishing_of`: the cohomology sheaves of the arithmetic
  `Rf_! Lψ(x)` have zero geometric fibres, hence vanish.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj CategoryTheory.Functor

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

section Weil

variable {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

attribute [local instance 1100] CategoryTheory.instOverClass

/-- The Weil Artin–Schreier sheaf `Lψ(x)` on the line, written as the tensor product of
`artinSchreierOf ψ (1 · x)` with the constant sheaf, so that the Weil vanishing applies. -/
abbrev weilLine (ψ : AddChar k (PadicAlgCl ℓ)) : WeilSheaf k ℓ (affineLine k) :=
  (artinSchreierOf ψ ((affineLine k ↘ Spec (.of k)).appTop 1 *
      Scheme.Hom.appTop (𝟙 (affineLine k)) (AffineSpace.coord _ PUnit.unit))).tensorObj
    (WeilSheaf.adicConstant k ℓ (affineLine k)) (isLisse_artinSchreierOf ψ _)

/-- The compactly supported cohomology of the Weil Artin–Schreier line vanishes. -/
theorem isZero_weil_derivedLowerShriek_weilLine (ψ : AddChar k (PadicAlgCl ℓ)) (hψ : ψ ≠ 1) :
    IsZero ((WeilComplex.derivedLowerShriek k ℓ (affineLine k ↘ Spec (.of k))).obj
      (WeilSheaf.toComplex.obj (weilLine ψ))) := by
  have hπ : IsPullback (affineLine k ↘ Spec (.of k)) (𝟙 (affineLine k))
      (Spec (.of k) ↘ Spec (.of k)) (affineLine k ↘ Spec (.of k)) :=
    IsPullback.id_vert _
  have h := WeilComplex.isZero_derivedLowerShriek_tensorLisse_artinSchreierOf_upperStar
    (l := ℓ) ψ hψ (affineLine k ↘ Spec (.of k)) (𝟙 (affineLine k)) hπ 1 isUnit_one
    (WeilSheaf.toComplex.obj (WeilSheaf.adicConstant k ℓ (Spec (.of k))))
  let e₁ := WeilComplex.upperStarAdicConstantIso (k₀ := k) (l := ℓ) (affineLine k ↘ Spec (.of k))
  let e₂ := WeilComplex.tensorLisseToComplexIso (k₀ := k) (l := ℓ)
    (artinSchreierOf ψ ((affineLine k ↘ Spec (.of k)).appTop 1 *
      Scheme.Hom.appTop (𝟙 (affineLine k)) (AffineSpace.coord _ PUnit.unit)))
    (isLisse_artinSchreierOf ψ _) (WeilSheaf.adicConstant k ℓ (affineLine k))
  exact h.of_iso ((WeilComplex.derivedLowerShriek k ℓ (affineLine k ↘ Spec (.of k))).mapIso
    (e₂.symm ≪≫ (WeilComplex.tensorLisse _ _).mapIso e₁.symm))

/-- The Weil Artin–Schreier sheaf of the function `1 · x`. -/
abbrev weilLineFactor (ψ : AddChar k (PadicAlgCl ℓ)) : WeilSheaf k ℓ (affineLine k) :=
  artinSchreierOf (l := ℓ) ψ ((affineLine k ↘ Spec (.of k)).appTop 1 *
    Scheme.Hom.appTop (𝟙 (affineLine k)) (AffineSpace.coord _ PUnit.unit))

omit [Fintype k] in
/-- The coordinate of the line defines its identity morphism. -/
theorem homOfSection_coord_line :
    affineLine.homOfSection (X := affineLine k) k (AffineSpace.coord (Spec (.of k)) PUnit.unit) =
      𝟙 (affineLine k) :=
  affineLine.homOfSection_coord

/-- `weilLine ψ` is the Weil Artin–Schreier sheaf `artinSchreier ψ 1`. -/
theorem nonempty_weilLine_iso (ψ : AddChar k (PadicAlgCl ℓ)) :
    Nonempty (weilLine (ℓ := ℓ) ψ ≅ artinSchreier ψ 1) := by
  have hf : (affineLine k ↘ Spec (.of k)).appTop 1 *
      Scheme.Hom.appTop (𝟙 (affineLine k)) (AffineSpace.coord (Spec (.of k)) PUnit.unit) =
        AffineSpace.coord (Spec (.of k)) PUnit.unit := by
    rw [map_one, one_mul, Scheme.Hom.id_appTop]
    rfl
  have hL : weilLineFactor (ℓ := ℓ) ψ =
      (WeilSheaf.upperStar (affineLine.homOfSection (X := affineLine k) k
        (AffineSpace.coord (Spec (.of k)) PUnit.unit))).obj (artinSchreier ψ 1) := by
    rw [weilLineFactor, hf, artinSchreierOf_eq]
  obtain ⟨eb⟩ := WeilSheaf.nonempty_iso_dual_dual (weilLineFactor (ℓ := ℓ) ψ)
    (isLisse_artinSchreierOf ψ _)
  exact ⟨(Iso.refl _ : weilLine (ℓ := ℓ) ψ ≅ _) ≪≫ eb.symm ≪≫ eqToIso hL ≪≫
    (WeilSheaf.upperStarCongr homOfSection_coord_line).app _ ≪≫
    (WeilSheaf.upperStarIdIso (affineLine k)).app _⟩

end Weil

section Arithmetic

variable {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]

omit [Fintype k] in
/-- The linear function `1 · x` is the coordinate. -/
theorem linearFunction_one : linearFunction k 1 = lineCoordinate k := by
  rw [linearFunction, map_one, map_one, one_mul]

/-- The Artin–Schreier line in degree `0` is bounded constructible. -/
theorem boundedConstructible_artinSchreierLine {ψ : AddChar k (PadicAlgCl ℓ)} (hψ : ψ ≠ 1) :
    boundedConstructible (condensedRingObj (Profinite.padicAlgClRingObj ℓ) (affineLine k))
      ((DerivedCategory.singleFunctor _ 0).obj (artinSchreierLine k ℓ ψ)) := by
  have hψ' : condensedFourierCharacter k ℓ ψ ≠ 1 := by
    let : Nontrivial (MonObj.Γ (Profinite.padicAlgClRingObj.{u} ℓ)) :=
      ⟨⟨1, 0, fun h ↦ Profinite.PadicAlgCl.one_ne_zero_end_regular ℓ
        (by rw [← map_one Mod.regularEndRingHom, h, map_zero])⟩⟩
    intro h
    apply hψ
    ext a
    apply (Profinite.PadicAlgCl.constRingHom.{u} ℓ).injective
    have ha := congrArg
      (fun c : AddChar k (MonObj.Γ (Profinite.padicAlgClRingObj.{u} ℓ)) ↦ c a) h
    simpa [condensedFourierCharacter] using ha
  obtain ⟨_, ⟨U, hU⟩, _⟩ := condensedArtinSchreierSheafOf_lisse_tensor_inv k ℓ (affineLine k)
    (condensedFourierCharacter k ℓ ψ) hψ' (lineCoordinate k) (lineCoordinate k)
  have hfree : IsLocallyFree (condensedRingObj (Profinite.padicAlgClRingObj ℓ) (affineLine k))
      (artinSchreierLine k ℓ ψ) := by
    apply (isLocallyFree_iff _).2
    refine ⟨U, fun i ↦ ⟨1, ?_⟩⟩
    exact ⟨(hU i).some ≪≫
      (biproductUniqueIso (fun _ : Fin 1 ↦
        Mod.regular (condensedRingObj (Profinite.padicAlgClRingObj ℓ) (U.X i)))).symm⟩
  exact boundedConstructible_singleFunctor_zero_obj _ _ hfree.isConstructibleModuleObject

attribute [local instance] Compactification.over
attribute [local instance 1100] CategoryTheory.instOverClass

/-- **Vanishing of the compactly supported cohomology of a nontrivial Artin–Schreier line,
from the comparison with Weil sheaves.** -/
theorem artinSchreierLineCompactCohomologyVanishing_of
    (hAS : ArithmeticArtinSchreierWeilComparisonStatement.{u}) :
    ArtinSchreierLineCompactCohomologyVanishingStatement.{u} := by
  intro k _ _ ℓ _ _ ψ hψ
  let M := artinSchreierLine k ℓ ψ
  have hW := isZero_weil_derivedLowerShriek_weilLine (k := k) (ℓ := ℓ) ψ hψ
  obtain ⟨eW⟩ := nonempty_weilLine_iso (k := k) (ℓ := ℓ) ψ
  obtain ⟨eAS⟩ := hAS k ℓ ψ 1
  rw [linearFunction_one] at eAS
  let α : (ProEtaleWeilSheaf.toCondensed k ℓ (affineLine k)).obj (weilLine (ℓ := ℓ) ψ).obj ≅
      (geometricFiberWeilLowerStar (Profinite.padicAlgClRingObj ℓ)
        (affineLine k ↘ Spec (CommRingCat.of k))).obj M :=
    (ProEtaleWeilSheaf.toCondensed k ℓ (affineLine k)).mapIso
      ((WeilSheaf.objectProperty k ℓ (affineLine k)).ι.mapIso eW) ≪≫ eAS.symm
  let c₀ := WeilComplex.structureMorphismCompactification (k₀ := k) (affineLine k)
  have hZ0 : IsZero ((rightDerivedLowerShriekOfCompactification (Profinite.padicAlgClRingObj ℓ)
      c₀).obj ((DerivedCategory.singleFunctor _ 0).obj M)) := by
    apply DerivedCategory.isZero_of_forall_isZero_homology
    intro j
    refine isZero_of_isZero_geometricFiberWeilLowerStar (Profinite.padicAlgClRingObj ℓ) (k := k)
      (Spec (CommRingCat.of k) ↘ Spec (CommRingCat.of k)) ?_
    refine IsZero.of_iso ?_
      (WeilComplex.toCondensedHomologySheafDerivedLowerShriekIso (weilLine (ℓ := ℓ) ψ) M α j).symm
    exact (ProEtaleWeilSheaf.toCondensed k ℓ (Spec (CommRingCat.of k))).map_isZero
      ((WeilSheaf.objectProperty k ℓ _).ι.map_isZero
        ((WeilComplex.homologySheaf j).map_isZero hW))
  let K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧ :=
    ⟨(DerivedCategory.singleFunctor _ 0).obj M, boundedConstructible_artinSchreierLine hψ⟩
  let c₁ : Compactification (fourierLineStructure k).left := c₀
  let c₂ : Compactification (fourierLineStructure k).left :=
    affineTraceLineCompactification (Spec (.of k))
  have e₁ := (boundedConstructibleLowerShriekOfCompactificationCompatibility ℓ
    (f := fourierLineStructure k) c₁).app K
  have e₂ := (boundedConstructibleLowerShriekOfCompactificationCompatibility ℓ
    (f := fourierLineStructure k) c₂).app K
  have e₃ := (boundedConstructibleLowerShriekOfCompactificationIso_padicAlgCl ℓ c₁ c₂).app K
  exact hZ0.of_iso (e₂.symm ≪≫ (boundedConstructible _).ι.mapIso e₃.symm ≪≫ e₁)

/-- **The reduction of the vanishing to the comparison with Weil sheaves.** -/
theorem artinSchreierLineCompactCohomologyVanishingReduction :
    ArtinSchreierLineCompactCohomologyVanishingReductionStatement.{u} :=
  artinSchreierLineCompactCohomologyVanishing_of

end Arithmetic

end Langlands.Henniart.Laumon
