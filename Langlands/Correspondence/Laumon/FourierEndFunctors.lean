import Langlands.Correspondence.Laumon.CohomologySheafConstructible
import Langlands.Correspondence.Laumon.LocalFourierInverse
import Langlands.Correspondence.Laumon.TameCovers

/-!
# Functors between lisse sheaves on `𝔾_m`, the affine line and the punctured end traits

In Laumon (1987), (2.5.6), printed p. 169, let `F` be the canonical extension of a lisse sheaf
`V` on the punctured trait at `0` and `M` the Fourier–Deligne transform of `j_!F`. The
restriction of `M` to the punctured trait at dual infinity gives the forward local transform
`F^(0,∞')(V)`. The exchanged local transform of that restriction is identified with the
degree-zero vanishing cycles at the origin of the second global transform, and global Fourier
inversion then gives the composite up to reflection and Tate twist. All these identifications
are natural in `V`. This module packages restriction, extension by zero and ordinary cohomology
sheaves as functors, for use in such comparisons:

* `gmEndRestriction`: the restriction `F ↦ F|η_e` of lisse sheaves on `𝔾_m` to the punctured
  end trait at `e`;
* `lisseComplexFunctor`: lisse sheaves as bounded constructible complexes in degree `0`;
* `zeroExtensionFunctor`: the extension by zero `F ↦ j_!F` along an open immersion, as bounded
  constructible complexes;
* `lineEndCohomologyFunctor`: the `n`-th cohomology sheaf of a bounded constructible complex on
  the affine line, restricted to a punctured end trait, as a lisse sheaf there.

It also records that a lift of a local Fourier phase (`IsLocalFourierLisseLift`) on some inputs
gives a lift on the inputs obtained by precomposition with any functor
(`IsLocalFourierLisseLift.precomp`).
-/

noncomputable section

universe u v w v' w'

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

open LocalNumerical

section Restriction

variable (k : Type u) [Field k] (ℓ : ℕ) [Fact ℓ.Prime] (e : FourierEnd)

/-- The pullback along `puncturedEndToGm k e` of a morphism of lisse sheaves on `𝔾_m`. -/
def gmEndRestrictionMap {F F' : LisseSheaf ℓ (gmOpen k)} (φ : F ⟶ F') :
    F.upperStar ℓ (puncturedEndToGm k e) ⟶ F'.upperStar ℓ (puncturedEndToGm k e) :=
  ObjectProperty.homMk ((adicUpperStar ℓ (puncturedEndToGm k e)).map φ.hom)

/-- The restriction of lisse sheaves on `𝔾_m` to the punctured end trait at `e`: the pullback
along `puncturedEndToGm k e`. -/
def gmEndRestriction : LisseSheaf ℓ (gmOpen k) ⥤ LisseSheaf ℓ (puncturedEnd k e) where
  obj F := F.upperStar ℓ (puncturedEndToGm k e)
  map φ := gmEndRestrictionMap k ℓ e φ
  map_id F := by
    apply ObjectProperty.hom_ext
    exact (adicUpperStar ℓ (puncturedEndToGm k e)).map_id F.obj
  map_comp φ ψ := by
    apply ObjectProperty.hom_ext
    exact (adicUpperStar ℓ (puncturedEndToGm k e)).map_comp φ.hom ψ.hom

theorem gmEndRestriction_obj (F : LisseSheaf ℓ (gmOpen k)) :
    (gmEndRestriction k ℓ e).obj F = F.upperStar ℓ (puncturedEndToGm k e) :=
  rfl

end Restriction

/-- A lift on the inputs `I` gives, after precomposition with any functor `H`, a lift on the
inputs `H ⋙ I`. -/
theorem IsLocalFourierLisseLift.precomp {k : Type u} [Field k] [Fintype k] {ℓ : ℕ}
    [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)] {ψ : AddChar k (PadicAlgCl ℓ)}
    {φ : LocalFourierPhase} {S : LocalFourierSystem k} {e₁ e₂ : FourierEnd} {C : Type v}
    [Category.{w} C] {I : C ⥤ LocalFourierEndLisse k ℓ e₁}
    {F : C ⥤ LocalFourierEndLisse k ℓ e₂} (h : IsLocalFourierLisseLift ℓ ψ φ S I F)
    {D : Type v'} [Category.{w'} D] (H : D ⥤ C) :
    IsLocalFourierLisseLift ℓ ψ φ S (H ⋙ I) (H ⋙ F) := by
  obtain ⟨θ, h₁, h₂⟩ := h
  exact ⟨fun X => θ (H.obj X), fun X => h₁ _, fun X Y g x => h₂ _ _ (H.map g) x⟩

section Complexes

variable (k : Type u) [Field k] (ℓ : ℕ) [Fact ℓ.Prime]

/-- Lisse sheaves on `U` as bounded constructible complexes concentrated in degree `0`; its
value at `F` is `lisseComplex ℓ U F`. -/
def lisseComplexFunctor (U : Scheme.{u}) [CompactSpace U] [QuasiSeparatedSpace U] :
    LisseSheaf ℓ U ⥤ Dᵇc(U)⟦Profinite.padicAlgClRingObj ℓ⟧ :=
  (boundedConstructible _).lift
    ((adicLisseSheaf ℓ U).ι ⋙ (adicSheafEquivCondensedMod ℓ U).functor ⋙
      DerivedCategory.singleFunctor _ 0)
    fun F => (lisseComplex ℓ U F).property

theorem lisseComplexFunctor_obj (U : Scheme.{u}) [CompactSpace U] [QuasiSeparatedSpace U]
    (F : LisseSheaf ℓ U) : (lisseComplexFunctor ℓ U).obj F = lisseComplex ℓ U F :=
  rfl

/-- The `n`-th cohomology sheaf of a bounded constructible complex on the affine line,
restricted to the punctured end trait at `e` (through `puncturedEndToLine k e`); it is lisse
because the punctured trait is the spectrum of a field
(`isAdicLisseSheaf_upperStar_curveCohomologySheaf_of_isField`). -/
def lineEndCohomologyFunctor (e : FourierEnd) (n : ℤ) :
    Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧ ⥤ LocalFourierEndLisse k ℓ e :=
  haveI : IsNoetherian (affineLine k) := isNoetherian_left (fourierLine k)
  (adicLisseSheaf ℓ _).lift
    ((boundedConstructible _).ι ⋙ DerivedCategory.homologyFunctor _ n ⋙
      (adicSheafEquivCondensedMod ℓ _).inverse ⋙ adicUpperStar ℓ (puncturedEndToLine k e))
    fun K => isAdicLisseSheaf_upperStar_curveCohomologySheaf_of_isField ℓ
      (puncturedEndToLine k e) K n

theorem lineEndCohomologyFunctor_obj (e : FourierEnd) (n : ℤ)
    (K : Dᵇc((fourierLine k).left)⟦Profinite.padicAlgClRingObj ℓ⟧) :
    ((lineEndCohomologyFunctor k ℓ e n).obj K).obj =
      (puncturedEndToLine k e)^*ᵃ[ℓ].obj (curveCohomologySheaf ℓ (fourierLine k).left K n) :=
  rfl

variable [Fintype k] [Fact (ringChar k ≠ ℓ)]

/-- The extension by zero `F ↦ j_!F` of lisse sheaves on an open `U` of `X` to `X`, as complexes
concentrated in degree `0`; its value at `F` is `zeroExtendedLisse`. -/
def zeroExtensionFunctor (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom]
    [QuasiCompact X.hom] [IsSeparated X.hom] (U : X.left.Opens) :
    LisseSheaf ℓ U ⥤ Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧ :=
  Functor.comp (E := Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (lisseComplexFunctor ℓ (openOver X U).left)
    (boundedConstructibleOpenImmersionLowerShriek (Profinite.padicAlgClRingObj ℓ) ℓ
      (openOverHom X U))

theorem zeroExtensionFunctor_obj (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom]
    [QuasiCompact X.hom] [IsSeparated X.hom] (U : X.left.Opens) (F : LisseSheaf ℓ U) :
    (zeroExtensionFunctor k ℓ X U).obj F = zeroExtendedLisse k ℓ X U F :=
  rfl

end Complexes

end Langlands.Henniart.Laumon
