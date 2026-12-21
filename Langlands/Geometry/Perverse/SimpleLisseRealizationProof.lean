import Langlands.Geometry.Perverse.SimpleLisseRealization
import Langlands.Geometry.Perverse.LisseHeartProof
import Langlands.Geometry.Perverse.LisseRealizationProof
import Langlands.Correspondence.Laumon.CohomologySheafWeilVanishing
import Langlands.Correspondence.Laumon.CondensedLisseVanishing

/-! # Irreducible Weil cohomology of a simple lisse perverse sheaf -/

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open AlgebraicGeometry.ProEtale Langlands.Henniart.Laumon
open scoped CategoryTheory.Obj CategoryTheory.Functor
open DerivedCategory.TStructure

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

variable {ℓ : ℕ} [Fact ℓ.Prime]

/-- An irreducible locally free condensed module gives an irreducible adic local system. -/
theorem IrreducibleLisse.adic {Y : Scheme.{u}} {M : Modules ℓ Y} (h : IrreducibleLisse ℓ M) :
    IsIrreducibleAdicLocalSystem ((adicSheafEquivCondensedMod ℓ Y).inverse.obj M) := by
  let E := adicSheafEquivCondensedMod ℓ Y
  refine ⟨isAdicLisseSheaf_inverse_obj_of_isLocallyFree h.1, fun hz ↦ h.2.1 ?_, ?_⟩
  · exact (E.functor.map_isZero hz).of_iso (E.counitIso.app M).symm
  intro N i hi hN
  by_cases e : i = 0
  · left
    rw [IsZero.iff_id_eq_zero]
    exact (cancel_mono i).mp (by simp [e])
  · right
    have hn : E.functor.map i ≫ (E.counitIso.app M).hom ≠ 0 := by
      intro he
      exact e (E.functor.map_eq_zero_iff.mp ((cancel_mono (E.counitIso.app M).hom).mp
        (by rw [he, zero_comp])))
    have := h.2.2 _ hN.isLocallyFree _ hn
    have : IsIso (E.functor.map i) := IsIso.of_isIso_comp_right _ (E.counitIso.app M).hom
    exact isIso_of_reflects_iso i E.functor

private lemma irreducibleOfIso {k : Type u} [Field k] [Finite k] [Fact (ringChar k ≠ ℓ)]
    {X : Scheme.{u}} [X.Over (Spec (.of k))] {F G : WeilSheaf k ℓ X} (e : F ≅ G)
    (hG : G.IsIrreducibleLisse) : F.IsIrreducibleLisse := by
  refine ⟨IsAdicLisseSheaf.of_iso ((Endofunctor.IsoAlgebra.forget _).mapIso
      ((WeilSheaf.objectProperty k ℓ X).ι.mapIso e.symm)) hG.1,
    fun h ↦ hG.2.1 (h.of_iso e.symm), fun A f hf hA ↦ ?_⟩
  rcases hG.2.2 A (f ≫ e.hom) inferInstance hA with h | h
  · exact Or.inl h
  · exact Or.inr (IsIso.of_isIso_comp_right f e.hom)

set_option maxHeartbeats 1000000 in
/-- The unique nonzero Weil cohomology sheaf in the lisse simple case. -/
theorem simpleLisseRealization : SimpleLisseRealizationStatement.{u} := by
  intro ℓ _
  refine ⟨fun _ _ h ↦ h.adic, ?_⟩
  intro k _ _ _ X _ _ _ _ _ d _ K hS hK
  obtain ⟨M, hl, ⟨e⟩, hi⟩ := (lisseHeart k (Or.inl inferInstance) ℓ Fact.out X.left X.hom d).2 K hK
  have hM := (hi hS).adic
  let E := adicSheafEquivCondensedMod ℓ X.left
  have e' : K.obj.obj ≅ (DerivedCategory.singleFunctor _ (-(d : ℤ))).obj M :=
    (boundedConstructible (coeff ℓ X.left)).ι.mapIso e
  constructor
  · have : Smooth (X.left ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth d X.hom
    have : LocallyOfFiniteType (X.left ↘ Spec (.of k)) := ‹LocallyOfFiniteType X.hom›
    have : QuasiCompact (X.left ↘ Spec (.of k)) := ‹QuasiCompact X.hom›
    have : IsSeparated (X.left ↘ Spec (.of k)) := ‹IsSeparated X.hom›
    have a : curveCohomologySheaf ℓ X.left K.obj (-(d : ℤ)) ≅ E.inverse.obj M :=
      E.inverse.mapIso ((DerivedCategory.homologyFunctor _ (-(d : ℤ))).mapIso e' ≪≫
        (DerivedCategory.singleFunctorCompHomologyFunctorIso _ (-(d : ℤ))).app M)
    refine irreducibleOfIso ?_ (lisseRealization k ℓ X.left _ hM)
    exact ObjectProperty.isoMk _ (weilRealizationHomologySheafIso k ℓ X K.obj (-(d : ℤ)) ≪≫
      (ProEtaleWeilSheaf.geometricFiberPullback k ℓ X.left).mapIso a)
  · intro i hi
    apply (isZero_homologySheaf_weilRealization_iff k ℓ X K.obj i).mpr
    apply E.inverse.map_isZero
    apply IsZero.of_iso _ ((DerivedCategory.homologyFunctor _ i).mapIso e')
    rcases lt_or_gt_of_ne hi with h | h
    · exact DerivedCategory.isZero_of_isGE _ (-(d : ℤ)) i h
    · exact DerivedCategory.isZero_of_isLE _ (-(d : ℤ)) i h

end Langlands.Geometry.Perverse
