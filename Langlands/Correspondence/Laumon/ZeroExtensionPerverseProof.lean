import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.FourierZeroExtensionInputs
import Langlands.Correspondence.Laumon.LissePunctualSubsheaf
import Langlands.Correspondence.Laumon.ZeroExtensionWeilStalk
import Langlands.Correspondence.Laumon.LisseStalkDimension
import Langlands.Correspondence.Laumon.CohomologySheafRestriction
import Langlands.Correspondence.Laumon.CurvePerverseLocalTerms

/-!
# `j_!F[1]` is perverse

Proof of `Langlands.Henniart.Laumon.ZeroExtensionPerverseStatement`: for a lisse sheaf `F` on an
open `U` of a smooth curve `X` over a finite field, with inclusion `j : U → X`, the Weil
realization of `j_!F[1]` is curve perverse.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

section Lisse

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [CompactSpace X.left] [QuasiSeparatedSpace X.left] (F : ProEtale.LisseSheaf ℓ X.left)

/-- The cohomology sheaves `𝓗ⁿ`, `n ≠ 0`, of the Weil realization of a lisse sheaf placed in
degree `0` vanish: on the geometric fibre they are the pullbacks of the cohomology sheaves
`𝓗ⁿ F = 0` (`weilRealizationHomologySheafIso`). -/
theorem isZero_weilHomologySheaf_lisseComplex {n : ℤ} (hn : n ≠ 0) :
    IsZero ((WeilComplex.homologySheaf n).obj
      ((weilRealization k ℓ X).obj (lisseComplex ℓ X.left F))) :=
  WeilSheaf.isZero_iff_isZero_carrier.2
    ((Functor.map_isZero ((X.left ↘ Spec (.of k)).geometricFiberProj)^*ᵃ[ℓ]
      (isZero_curveCohomologySheaf_lisseComplex ℓ X.left F hn)).of_iso
      ((Endofunctor.IsoAlgebra.forget _).mapIso (weilRealizationHomologySheafIso k ℓ X _ n)))

/-- The cohomology sheaf `𝓗⁰` of the Weil realization of a lisse sheaf `F` placed in degree `0`
is lisse: its underlying sheaf on the geometric fibre is the pullback of `𝓗⁰ = F`. -/
theorem isLisse_weilHomologySheaf_zero_lisseComplex :
    ((WeilComplex.homologySheaf 0).obj
      ((weilRealization k ℓ X).obj (lisseComplex ℓ X.left F))).IsLisse :=
  IsAdicLisseSheaf.of_iso
    ((Endofunctor.IsoAlgebra.forget _).mapIso (weilRealizationHomologySheafIso k ℓ X _ 0 ≪≫
      (ProEtaleWeilSheaf.geometricFiberPullback k ℓ X.left).mapIso
        (curveCohomologySheafLisseComplexIso ℓ X.left F))).symm
    (F.property.upperStar _)

end Lisse

section ZeroExtension

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  (U : X.left.Opens) (F : ProEtale.LisseSheaf ℓ U)

/-- The cohomology sheaves of the Weil realization of the extension by zero `j_!K` of a bounded
constructible complex `K` on an open `U` are those of the extension by zero of the Weil
realization of `K`: `𝓗ⁿ(R(j_!K)) ≅ 𝓗ⁿ(j_!(R K))`. Weil realization commutes with extension by
zero (`weilRealizationOpenImmersionIso`), and `Rj₀! ≅ j_!` on Weil complexes
(`WeilComplex.nonempty_derivedLowerShriek_iso_extensionByZero`). -/
theorem nonempty_weilHomologySheaf_openImmersionLowerShriek_iso
    (K : Dᵇc(U)⟦Profinite.padicAlgClRingObj ℓ⟧) (n : ℤ) :
    letI : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
    letI : QuasiCompact (X.left ↘ Spec (.of k)) := ‹QuasiCompact X.hom›
    letI : IsSeparated (X.left ↘ Spec (.of k)) := ‹IsSeparated X.hom›
    Nonempty ((WeilComplex.homologySheaf n).obj ((weilRealization k ℓ X).obj
        ((boundedConstructibleOpenImmersionLowerShriek (Profinite.padicAlgClRingObj ℓ) ℓ
          (openOverHom X U)).obj K)) ≅
      (WeilComplex.homologySheaf n).obj
        ((WeilComplex.extensionByZero (openOverHom X U).left).obj
          ((weilRealization k ℓ (openOver X U)).obj K))) := by
  have : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
  have : QuasiCompact (X.left ↘ Spec (.of k)) := ‹QuasiCompact X.hom›
  have : IsSeparated (X.left ↘ Spec (.of k)) := ‹IsSeparated X.hom›
  obtain ⟨e⟩ := WeilComplex.nonempty_derivedLowerShriek_iso_extensionByZero (k₀ := k) (l := ℓ)
    (openOverHom X U).left
  exact ⟨(WeilComplex.homologySheaf n).mapIso
      ((weilRealizationOpenImmersionIso ℓ (openOverHom X U)).app K) ≪≫
    (WeilComplex.homologySheaf n).mapIso (e.app _)⟩

/-- The cohomology sheaves of the Weil realization of the extension by zero `j_!K` of a bounded
constructible complex `K` on an open `U` are the extensions by zero of those of the Weil
realization of `K`: `𝓗ⁿ(R(j_!K)) ≅ j_! 𝓗ⁿ(R K)`, by
`nonempty_weilHomologySheaf_openImmersionLowerShriek_iso` and the exactness of `j_!`
(`weilHomologySheafExtensionByZeroIso`). -/
theorem nonempty_weilHomologySheaf_openImmersionLowerShriek_iso_extensionByZero
    (K : Dᵇc(U)⟦Profinite.padicAlgClRingObj ℓ⟧) (n : ℤ) :
    Nonempty ((WeilComplex.homologySheaf n).obj ((weilRealization k ℓ X).obj
        ((boundedConstructibleOpenImmersionLowerShriek (Profinite.padicAlgClRingObj ℓ) ℓ
          (openOverHom X U)).obj K)) ≅
      (WeilSheaf.extensionByZero (openOverHom X U).left).obj
        ((WeilComplex.homologySheaf n).obj ((weilRealization k ℓ (openOver X U)).obj K))) := by
  obtain ⟨e⟩ := nonempty_weilHomologySheaf_openImmersionLowerShriek_iso k ℓ X U K n
  exact ⟨e ≪≫ weilHomologySheafExtensionByZeroIso (openOverHom X U).left _ n⟩

/-- The cohomology sheaves `𝓗ⁿ`, `n ≠ 0`, of the Weil realization of `j_!F` vanish. -/
theorem isZero_weilHomologySheaf_zeroExtendedLisse {n : ℤ} (hn : n ≠ 0) :
    IsZero ((WeilComplex.homologySheaf n).obj ((weilRealization k ℓ X).obj
      ((boundedConstructibleOpenImmersionLowerShriek (Profinite.padicAlgClRingObj ℓ) ℓ
        (openOverHom X U)).obj (lisseComplex ℓ (openOver X U).left F)))) := by
  obtain ⟨e⟩ := nonempty_weilHomologySheaf_openImmersionLowerShriek_iso_extensionByZero k ℓ X U
    (lisseComplex ℓ (openOver X U).left F) n
  exact (Functor.map_isZero _
    (isZero_weilHomologySheaf_lisseComplex k ℓ (openOver X U) F hn)).of_iso e

variable [SmoothOfRelativeDimension 1 X.hom] [IsIntegral X.left]

/-- The Weil realization of `j_!F[1]` is curve perverse, with the canonical structure of
`X.left` over `Spec k` given by the instance `OverClass.fromOver`. -/
theorem isCurvePerverse_weilRealization_shift_zeroExtendedLisse :
    WeilComplex.IsCurvePerverse ((weilRealization k ℓ X).obj
      ((shiftFunctor _ (1 : ℤ)).obj
        ((boundedConstructibleOpenImmersionLowerShriek (Profinite.padicAlgClRingObj ℓ) ℓ
          (openOverHom X U)).obj (lisseComplex ℓ (openOver X U).left F)))) := by
  have : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
  have : QuasiCompact (X.left ↘ Spec (.of k)) := ‹QuasiCompact X.hom›
  have : IsSeparated (X.left ↘ Spec (.of k)) := ‹IsSeparated X.hom›
  let K := (boundedConstructibleOpenImmersionLowerShriek (Profinite.padicAlgClRingObj ℓ) ℓ
    (openOverHom X U)).obj (lisseComplex ℓ (openOver X U).left F)
  have hsh : ∀ a n : ℤ, 1 + a = n → ((WeilComplex.homologySheaf a).obj
      ((weilRealization k ℓ X).obj ((shiftFunctor _ (1 : ℤ)).obj K)) ≅
        (WeilComplex.homologySheaf n).obj ((weilRealization k ℓ X).obj K)) := fun a n h ↦
    (WeilComplex.homologySheaf a).mapIso ((weilRealizationShiftIso ℓ X 1).app K) ≪≫
      WeilComplex.homologySheafShiftIso _ 1 a n h
  have hz : ∀ a : ℤ, a ≠ -1 → IsZero ((WeilComplex.homologySheaf a).obj
      ((weilRealization k ℓ X).obj ((shiftFunctor _ (1 : ℤ)).obj K))) := fun a ha ↦
    (isZero_weilHomologySheaf_zeroExtendedLisse k ℓ X U F (n := 1 + a) (by omega)).of_iso
      (hsh a _ rfl)
  have hX : genericPoint X.left ∉ X.left.finitePoints := fun h ↦
    genericPoint_notMem_image_finitePoints X Set.univ ⟨⟨_, h⟩, trivial, rfl⟩
  refine ⟨⟨fun a ha ↦ hz a (by omega), ?_⟩, ⟨fun a ha ↦ hz a (by omega), ?_⟩⟩
  · rw [WeilSheaf.support_eq_empty_of_isZero (hz 0 (by norm_num))]
    exact Set.finite_empty
  · intro G i _ hG
    obtain ⟨e⟩ := nonempty_weilHomologySheaf_openImmersionLowerShriek_iso_extensionByZero k ℓ X U
      (lisseComplex ℓ (openOver X U).left F) 0
    have e' := hsh (-1) 0 (by norm_num)
    exact isZero_of_mono_extensionByZero_of_isLisse (openOverHom X U).left hX
      (isLisse_weilHomologySheaf_zero_lisseComplex k ℓ (openOver X U) F) (i ≫ e'.hom ≫ e.hom) hG

end ZeroExtension

/-- **`j_!F[1]` is perverse.** For a lisse sheaf `F` on an open `U` of a smooth curve `X` over a
finite field, with inclusion `j : U → X`, the Weil realization of `j_!F[1]` is curve perverse:
its cohomology sheaves vanish outside degree `-1`, `𝓗⁻¹` is isomorphic to `j_! M` for a lisse
Weil sheaf `M` on `U` (zero when `F` is zero), and `j_! M` has no nonzero subsheaf of finite
support, the generic point of the curve not being a closed point. -/
theorem zeroExtensionPerverse : ZeroExtensionPerverseStatement.{u} := by
  intro k _ _ ℓ _ _ X _ _ _ _ _ U F
  have hK : zeroExtendedLisse k ℓ X U F =
      (boundedConstructibleOpenImmersionLowerShriek (Profinite.padicAlgClRingObj ℓ) ℓ
        (openOverHom X U)).obj (lisseComplex ℓ (openOver X U).left F) := rfl
  rw [hK]
  exact isCurvePerverse_weilRealization_shift_zeroExtendedLisse k ℓ X U F

end Langlands.Henniart.Laumon
