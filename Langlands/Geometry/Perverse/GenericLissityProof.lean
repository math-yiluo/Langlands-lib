import Langlands.Geometry.Perverse.GenericLissity
import WeilConjectures.TraceFormula.ConstructibleGeneration
import WeilConjectures.WeilSheaf.SmoothLisseOpen
import WeilConjectures.AlgebraicGeometry.DimensionFiniteTypeField
import WeilConjectures.Mathlib.AlgebraicGeometry.Morphisms.Smooth
import WeilConjectures.Topology.KrullDimension.Open
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.LocallyFreeOfFinitelyPresentedField
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.LowerShriek.Constructible

/-! # A common smooth open for the cohomology sheaves -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.Obj CategoryTheory.Functor
open AlgebraicGeometry.ProEtale.CondensedRing

namespace Langlands.Geometry.Perverse

attribute [local instance 30000] adicDerived

variable (ℓ : ℕ) [Fact ℓ.Prime] {X : Scheme.{u}}

private def presentedOn (M : Modules ℓ X) (U : X.Opens) : Prop :=
  ProEtale.IsLocallyFinitelyPresented (coeff ℓ U.toScheme)
    ((U.ι)^*⟦Profinite.padicAlgClRingObj ℓ⟧.obj M)

private theorem presentedOn_mono (M : Modules ℓ X) {U V : X.Opens} (h : U ≤ V)
    (hv : presentedOn ℓ M V) : presentedOn ℓ M U := by
  exact (IsLocallyFinitelyPresented.upperStar _ (X.homOfLE h) hv).of_iso
    (((upperStarComp _ (X.homOfLE h) V.ι).app M).symm ≪≫
      (upperStarCongr _ (X.homOfLE_ι h)).app M)

private theorem shrinkModule [AlgebraicGeometry.IsReduced X] (M : Modules ℓ X)
    (hM : ProEtale.IsConstructibleModuleObject (coeff ℓ X) M)
    (U : X.Opens) (hu : (U : Set X).Nonempty) :
    ∃ V : X.Opens, V ≤ U ∧ (V : Set X).Nonempty ∧ presentedOn ℓ M V := by
  obtain ⟨S, hS⟩ := id hM
  obtain ⟨x, hx, hx'⟩ := S.dense_iUnion_interior_stratum.inter_open_nonempty U U.isOpen hu
  obtain ⟨i, hi⟩ := Set.mem_iUnion.mp hx'
  let V : X.Opens := U ⊓ ⟨interior (S.stratum i), isOpen_interior⟩
  refine ⟨V, inf_le_left, ⟨x, hx, hi⟩, ?_⟩
  obtain ⟨f, hf⟩ := exists_comp_eq_of_isImmersion_of_isReduced (S.immersion i) V.ι (by
    rw [V.range_ι, S.range_immersion]
    exact fun _ hy ↦ interior_subset hy.2)
  exact (IsLocallyFinitelyPresented.upperStar _ f
    ((isLocallyFinitelyPresented_mapMod_iff _ _ _).mp (hS i))).of_iso
      (((upperStarComp _ f (S.immersion i)).app M).symm ≪≫ (upperStarCongr _ hf).app M)

private theorem shrinkInterval [AlgebraicGeometry.IsReduced X] (K : Db ℓ X)
    (U : X.Opens) (hu : (U : Set X).Nonempty) (s : Finset ℤ) :
    ∃ V : X.Opens, V ≤ U ∧ (V : Set X).Nonempty ∧
      ∀ q ∈ s, presentedOn ℓ ((ordinary ℓ X q).obj K) V := by
  induction s using Finset.induction_on with
  | empty => exact ⟨U, le_rfl, hu, by simp⟩
  | @insert q s _ ih =>
    obtain ⟨V, hVU, hV, hs⟩ := ih
    obtain ⟨W, hWV, hW, hq⟩ := shrinkModule ℓ ((ordinary ℓ X q).obj K) (K.property.2 q) V hV
    refine ⟨W, hWV.trans hVU, hW, fun r hr ↦ ?_⟩
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact hq
    · exact presentedOn_mono ℓ _ hWV (hs r hr)

set_option maxHeartbeats 800000 in
/-- Shrink any given nonempty open to an affine open of simultaneous lissity. -/
theorem exists_affine_lisse [AlgebraicGeometry.IsReduced X] [TopologicalSpace.NoetherianSpace X]
    (K : Db ℓ X) (U : X.Opens) (hu : (U : Set X).Nonempty) :
    ∃ V : X.Opens, V ≤ U ∧ (V : Set X).Nonempty ∧ IsAffineOpen V ∧
      LisseCohomology ℓ ((pull ℓ V.ι).obj K) := by
  obtain ⟨⟨a, b, hab⟩, _⟩ := (ProEtale.mem_boundedConstructible_iff _ _).mp K.property
  obtain ⟨W, hw, ⟨x, hx⟩, hs⟩ := shrinkInterval ℓ K U hu (Finset.Icc a b)
  obtain ⟨_, ⟨V₀, hv, rfl⟩, hxv, hvw⟩ := X.isBasis_affineOpens.exists_subset_of_mem_open hx W.isOpen
  let V : X.Opens := V₀
  refine ⟨V, le_trans hvw hw, ⟨x, hxv⟩, hv, fun q ↦ ?_⟩
  have : TopologicalSpace.NoetherianSpace V.toScheme := V.ι.isOpenEmbedding.isInducing.noetherianSpace
  have hp : presentedOn ℓ ((ordinary ℓ X q).obj K) V := by
    by_cases hq : q ∈ Finset.Icc a b
    · exact presentedOn_mono ℓ _ hvw (hs q hq)
    · rw [Finset.mem_Icc] at hq
      exact IsLocallyFinitelyPresented.upperStar _ V.ι
        (ProEtale.isLocallyFinitelyPresented_of_isZero _ (hab q (by omega)))
  unfold presentedOn at hp
  exact isLocallyFree_of_isLocallyFinitelyPresented_of_noetherianSpace ℓ V.toScheme
    (hp.of_iso ((leftDerivedUpperStarHomologyIso _ V.ι q).app K.obj))

private theorem relativeDim {k : Type u} [Field k] (a : X ⟶ Spec (.of k))
    [Smooth a] [QuasiCompact a] [IrreducibleSpace X] :
    ∃ d : ℕ, SmoothOfRelativeDimension d a := by
  have ht := (topologicalKrullDim_lt_top_of_finiteType a).ne
  obtain ⟨e, he⟩ := WithBot.ne_bot_iff_exists.mp
    (ne_bot_of_le_ne_bot (by simp) (topologicalKrullDim_nonneg (X := X)))
  obtain ⟨d, rfl⟩ := ENat.ne_top_iff_exists.mp (show e ≠ ⊤ by rintro rfl; exact ht he.symm)
  exact ⟨d, (smoothOfRelativeDimension_iff_topologicalKrullDim_eq a d).mpr he.symm⟩

theorem genericLissity : GenericLissityStatement.{u} := by
  intro k _ _ ℓ _ X _ _ a _ _ K
  have : IsLocallyNoetherian X := LocallyOfFiniteType.isLocallyNoetherian a
  have : CompactSpace X := QuasiCompact.compactSpace_of_compactSpace a
  have : IsNoetherian X := ⟨⟩
  obtain ⟨U, ho, hi, hs⟩ := TopologicalSpace.exists_isOpen_isIrreducible_subset_of_dense
    a.smoothLocus.isOpen a.dense_smoothLocus_of_perfectField
  obtain ⟨V, hvu, hv, ha, hl⟩ := exists_affine_lisse ℓ K ⟨U, ho⟩ hi.nonempty
  have hir : IrreducibleSpace V := isIrreducible_iff_irreducibleSpace.mp
    (hi.2.subset_irreducible hv V.isOpen subset_rfl hvu)
  have : IrreducibleSpace V.toScheme := hir
  have : QuasiCompact V.ι := ⟨fun _ _ _ ↦ TopologicalSpace.NoetherianSpace.isCompact _⟩
  have : Smooth (V.ι ≫ a) := by
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← Scheme.Hom.preimage_smoothLocus_eq, eq_top_iff]
    exact fun x _ ↦ hs (hvu x.2)
  obtain ⟨d, hd⟩ := relativeDim (V.ι ≫ a)
  exact ⟨V, d, ha, hir, hd, hl⟩

end Langlands.Geometry.Perverse
