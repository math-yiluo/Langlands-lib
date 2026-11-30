import Langlands.Correspondence.Laumon.LocalTermsInputs
import WeilConjectures.WeilSheaf.CondensedModelGeometricFiberPullback
import WeilConjectures.SixFunctors.ProEtale.Adic.IrreducibleLisse

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

/-!
# Stalks of a cohomology sheaf on an open where it is lisse

Laumon 1987, (2.2.1), p. 155. If the cohomology sheaf `𝓗^i K` of a bounded constructible complex
on a smooth curve over a finite field is lisse on an open `U`, then at every closed point of `U`
the geometric stalk of `𝓗^i` of the Weil realization of `K` has the dimension of the generic
geometric stalk of `𝓗^i K` (`lisseStalkDimension`).
-/

namespace Langlands.Henniart.Laumon

section GeometricStalk

variable {l : ℕ} [Fact l.Prime]

/-- The geometric stalk of `H` at a composite `a ≫ g` is the geometric stalk of `g^* H` at `a`,
so the two have the same dimension. -/
theorem finrank_geometricStalkFunctor_comp {K : Type u} [Field K] [IsAlgClosed K]
    {Y Z : Scheme.{u}} (a : Spec (.of K) ⟶ Y) (g : Y ⟶ Z) (H : AdicSheaf l Z) :
    Module.finrank (PadicAlgCl l)
        ((WeilCoefficients.toModuleCat l).obj ((geometricStalkFunctor l (a ≫ g)).obj H)) =
      Module.finrank (PadicAlgCl l)
        ((WeilCoefficients.toModuleCat l).obj ((geometricStalkFunctor l a).obj ((g)^*ᵃ[l].obj H))) :=
  ((AdicSheaf.forget _ ⋙ Sheaf.Γ _ _ ⋙ WeilCoefficients.toModuleCat l).mapIso
    ((adicUpperStarComp l a g).app H)).toLinearEquiv.finrank_eq

/-- A geometric point of `Z` whose image lies in an open `U` factors through `U`. -/
theorem exists_comp_ι_eq {K : Type u} [Field K] {Z : Scheme.{u}} (U : Z.Opens)
    (s : Spec (.of K) ⟶ Z) (hs : s.base (IsLocalRing.closedPoint K) ∈ U) :
    ∃ t : Spec (.of K) ⟶ U, t ≫ U.ι = s := by
  have h : Set.range s.base ⊆ Set.range U.ι.base := by
    rintro _ ⟨y, rfl⟩
    rw [Scheme.Opens.range_ι]
    rwa [Subsingleton.elim y (IsLocalRing.closedPoint K)]
  exact ⟨IsOpenImmersion.lift U.ι s h, IsOpenImmersion.lift_fac _ _ _⟩

/-- If the restriction of `H` to an irreducible open `U` is lisse, then the geometric stalks of
`H` at any two geometric points lying in `U` have the same dimension. -/
theorem finrank_geometricStalkFunctor_eq_of_isAdicLisseSheaf {Z : Scheme.{u}} (U : Z.Opens)
    [IrreducibleSpace U] {H : AdicSheaf l Z} (hH : IsAdicLisseSheaf ((U.ι)^*ᵃ[l].obj H))
    {K : Type u} [Field K] [IsAlgClosed K] (s : Spec (.of K) ⟶ Z)
    (hs : s.base (IsLocalRing.closedPoint K) ∈ U)
    {K' : Type u} [Field K'] [IsAlgClosed K'] (s' : Spec (.of K') ⟶ Z)
    (hs' : s'.base (IsLocalRing.closedPoint K') ∈ U) :
    Module.finrank (PadicAlgCl l)
        ((WeilCoefficients.toModuleCat l).obj ((geometricStalkFunctor l s).obj H)) =
      Module.finrank (PadicAlgCl l)
        ((WeilCoefficients.toModuleCat l).obj ((geometricStalkFunctor l s').obj H)) := by
  obtain ⟨t, rfl⟩ := exists_comp_ι_eq U s hs
  obtain ⟨t', rfl⟩ := exists_comp_ι_eq U s' hs'
  rw [finrank_geometricStalkFunctor_comp, finrank_geometricStalkFunctor_comp]
  exact hH.finrank_geometricStalkFunctor_eq t t'

end GeometricStalk

section WeilStalk

variable (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
  (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]

/-- The `i`-th cohomology sheaf of the Weil realization of `K` is, as a pro-étale Weil sheaf,
the pullback `p^* 𝓗^i K` to the geometric fibre `p : X_k̄ → X` of the `i`-th cohomology sheaf
of `K`, with its canonical Weil structure: the pullback to the geometric fibre is exact. -/
def weilRealizationHomologySheafIso (K : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧) (i : ℤ) :
    letI : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
    ((WeilComplex.homologySheaf i).obj ((weilRealization k ℓ X).obj K)).obj ≅
      (ProEtaleWeilSheaf.geometricFiberPullback k ℓ X.left).obj
        (curveCohomologySheaf ℓ X.left K i) :=
  letI : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
  letI : IsSeparated (X.left ↘ Spec (.of k)) := inferInstanceAs (IsSeparated X.hom)
  letI : LocallyOfFiniteType (X.left ↘ Spec (.of k)) :=
    inferInstanceAs (LocallyOfFiniteType X.hom)
  letI : QuasiCompact (X.left ↘ Spec (.of k)) := inferInstanceAs (QuasiCompact X.hom)
  (ProEtaleWeilSheaf.toCondensed k ℓ X.left).preimageIso
    ((ProEtaleWeilSheaf.homologyFunctorCompToCondensedIso k ℓ X.left i).app _ ≪≫
      (DerivedCategory.homologyFunctor _ i).mapIso
        ((WeilComplex.finiteBaseNativeDescentComparison (k₀ := k) (l := ℓ)
          (X := X.left)).app K) ≪≫
      ((geometricFiberWeilLowerStar (Profinite.padicAlgClRingObj ℓ)
        (X.left ↘ Spec (CommRingCat.of k))).mapDerivedCategoryHomologyFunctorIso i).symm.app
          K.obj ≪≫
      (geometricFiberWeilLowerStar (Profinite.padicAlgClRingObj ℓ)
        (X.left ↘ Spec (CommRingCat.of k))).mapIso
        ((adicSheafEquivCondensedMod ℓ X.left).counitIso.app _).symm ≪≫
      ((ProEtaleWeilSheaf.geometricFiberPullbackCompToCondensedIso k ℓ X.left).app _).symm)

/-- The stalk dimension at a closed point `z` is the dimension of the geometric stalk of the
`i`-th cohomology sheaf of `K` at the geometric point of `X` over `z` used by the Weil stalk. -/
theorem stalkDimension_eq_finrank_geometricStalkFunctor
    (K : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧) (i : ℤ) (z : X.left.finitePoints) :
    stalkDimension k ℓ X K i z = Module.finrank (PadicAlgCl ℓ)
      ((WeilCoefficients.toModuleCat ℓ).obj ((geometricStalkFunctor ℓ
        (X.hom.geometricFiberPointOfFinitePoint z ≫ X.hom.geometricFiberProj)).obj
          (curveCohomologySheaf ℓ X.left K i))) := by
  let : X.left.Over (Spec (.of k)) := ⟨X.hom⟩
  rw [finrank_geometricStalkFunctor_comp]
  have e := (Endofunctor.IsoAlgebra.forget (WeilSheaf.frobeniusPullback k ℓ X.left)).mapIso
    (weilRealizationHomologySheafIso k ℓ X K i)
  exact ((geometricStalkFunctor ℓ (X.hom.geometricFiberPointOfFinitePoint z) ⋙
    WeilCoefficients.toModuleCat ℓ).mapIso e).toLinearEquiv.finrank_eq

end WeilStalk

section Generic

variable (ℓ : ℕ) [Fact ℓ.Prime] (X : Scheme.{u}) [IsIntegral X]

/-- The generic geometric stalk is the geometric stalk at the generic geometric point. -/
theorem genericStalk_finrank_eq (F : AdicSheaf ℓ X) :
    Module.finrank (PadicAlgCl ℓ) (genericStalk ℓ X F) = Module.finrank (PadicAlgCl ℓ)
      ((WeilCoefficients.toModuleCat ℓ).obj
        ((geometricStalkFunctor ℓ (genericGeometricPoint X)).obj F)) :=
  rfl

/-- The generic geometric point lies over the generic point. -/
theorem genericGeometricPoint_base :
    (genericGeometricPoint X).base (IsLocalRing.closedPoint (AlgebraicClosure X.functionField)) =
      genericPoint X := by
  exact (congrArg (fun p => X.fromSpecStalk (genericPoint X) p)
    (Subsingleton.elim (α := PrimeSpectrum X.functionField) _ _)).trans
      X.fromSpecStalk_closedPoint

end Generic

/-- **Stalks of a lisse cohomology sheaf.** -/
theorem lisseStalkDimension : LisseStalkDimensionStatement.{u} := by
  intro k _ _ ℓ _ _ X _ _ _ _ _ K i U hU z hz
  have hne : Nonempty U := ⟨⟨z.1, hz⟩⟩
  have : IrreducibleSpace U := inferInstance
  rw [stalkDimension_eq_finrank_geometricStalkFunctor, genericStalk_finrank_eq]
  refine finrank_geometricStalkFunctor_eq_of_isAdicLisseSheaf U hU _ ?_ _ ?_
  · rw [X.hom.geometricFiberPointOfFinitePoint_comp_geometricFiberProj_base z]
    exact hz
  · rw [genericGeometricPoint_base]
    obtain ⟨y, hy⟩ := hne
    exact (genericPoint_spec X.left).mem_open_set_iff U.isOpen |>.mpr ⟨y, trivial, hy⟩

end Langlands.Henniart.Laumon
