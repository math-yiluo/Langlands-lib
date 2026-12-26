import Langlands.Stabilization.Elliptic.TorusShaImage
import Langlands.Stabilization.Elliptic.KerOneFiniteLevel
import Langlands.Stabilization.Elliptic.AdelicTorusPlaces

/-! # The decomposition groups of the standard places of a Galois subfield of `F̄` -/

noncomputable section

namespace Langlands.Stabilization.Elliptic.TorusShaPlaces

open _root_.CategoryTheory NumberField IsDedekindDomain
open Langlands.ClassFieldTheory.Global Langlands.ClassFieldTheory.Local
open Langlands.Global.AdelicFunctoriality Langlands.Global.CompletionPadic
open Langlands.GaloisCohomology Langlands.Galois IdeleTensorSupport TorusTransfer
open scoped Langlands.Global.AdelicFunctoriality.FiniteExtension

set_option autoImplicit false

attribute [local instance] isGalois_adicCompletion FiniteExtension.local_finite

variable {F : Type} [Field F] [NumberField F] (K : IntermediateField F (AlgebraicClosure F))
  [IsGalois F K] [NumberField K]

/-- The finite place of `K` given by the standard embedding at `v`. -/
abbrev wf (v : HeightOneSpectrum (𝓞 F)) : HeightOneSpectrum (𝓞 K) :=
  localPlace (PlaceEmbeddings.standard F) K v

/-- The infinite place of `K` given by the standard embedding at `w`. -/
abbrev wi (w : InfinitePlace F) : InfinitePlace K :=
  realPlace (PlaceEmbeddings.standard F) K w

omit [IsGalois F K] [NumberField K] in
theorem comap_wi (w : InfinitePlace F) : (wi K w).comap (algebraMap F K) = w :=
  comap_realPlace_algebraMap _ K w

/-- At a finite place, the block subgroup is the decomposition subgroup of the standard
embedding. -/
theorem blockSubgroup_inl (v : HeightOneSpectrum (𝓞 F)) :
    blockSubgroup (wf K) (wi K) (.inl v) = KerOneFiniteLevel.decomp K (.inl v) := by
  let := completionAlgebra (PlaceEmbeddings.standard F) K v
  let := isScalarTower_completionAlgebra (PlaceEmbeddings.standard F) K v
  ext g
  constructor
  · rintro ⟨σ, rfl⟩
    obtain ⟨s, rfl⟩ := AlgEquiv.restrictNormalHom_surjective
      (F := v.adicCompletion F) (K₁ := (wf K v).adicCompletion K)
      (E := AlgebraicClosure (v.adicCompletion F)) σ
    exact ⟨s, finite_restrict (PlaceEmbeddings.standard F) K v s⟩
  · rintro ⟨s, rfl⟩
    exact ⟨_, (finite_restrict (PlaceEmbeddings.standard F) K v s).symm⟩

/-- At a real place, the block subgroup is the decomposition subgroup of the standard
embedding. -/
theorem blockSubgroup_inr_real (w : InfinitePlace F) (hw : w.IsReal) :
    blockSubgroup (wf K) (wi K) (.inr w) = KerOneFiniteLevel.decomp K (.inr ⟨w, hw⟩) := by
  ext g
  constructor
  · rintro ⟨g, rfl⟩
    exact mem_real_range (PlaceEmbeddings.standard F) K w hw g
      ((infinitePlaceEquiv_eq_self_iff (g : K ≃ₐ[F] K) _).mpr g.2)
  · rintro ⟨σ, rfl⟩
    exact ⟨⟨_, realRestrict_mem_stabilizer (PlaceEmbeddings.standard F) K w σ⟩, rfl⟩

/-- At an infinite place whose standard place above is unramified, the block subgroup is
trivial. -/
theorem blockSubgroup_inr_eq_bot (w : InfinitePlace F) (hu : (wi K w).IsUnramified F) :
    blockSubgroup (wf K) (wi K) (.inr w) = ⊥ := by
  have hs := (InfinitePlace.isUnramified_iff_stabilizer_eq_bot (k := F)).mp hu
  change (MulAction.stabilizer (K ≃ₐ[F] K) (wi K w)).subtype.range = ⊥
  rw [Subgroup.range_subtype, hs]

/-- At a complex place, the block subgroup is trivial. -/
theorem blockSubgroup_inr_complex (w : InfinitePlace F) (hw : w.IsComplex) :
    blockSubgroup (wf K) (wi K) (.inr w) = ⊥ :=
  blockSubgroup_inr_eq_bot K w
    (InfinitePlace.isUnramified_iff.mpr (Or.inr (by rw [comap_wi]; exact hw)))

/-- **The infinite lifts.** Assuming the comparison at real places, the restriction of the
fundamental class to the block subgroup of every infinite place lifts to the idèles. -/
theorem exists_lift_inr [FiniteDimensional F K] (hreal : RealFundamentalClassStatement.{0})
    (w : InfinitePlace F) :
    ∃ x : groupCohomology (Rep.res (blockSubgroup (wf K) (wi K) (.inr w)).subtype
        (relativeIdeleRepresentation F K)) 2,
      (groupCohomology.map (MonoidHom.id (blockSubgroup (wf K) (wi K) (.inr w)))
          ((Rep.resFunctor (blockSubgroup (wf K) (wi K) (.inr w)).subtype).map
            (ideleQuotientCoefficients F K)) 2).hom x =
        (groupCohomology.map (blockSubgroup (wf K) (wi K) (.inr w)).subtype (𝟙 _) 2).hom
          (arithmeticClasses F K) := by
  have hbot : blockSubgroup (wf K) (wi K) (.inr w) = ⊥ →
      ∃ x : groupCohomology (Rep.res (blockSubgroup (wf K) (wi K) (.inr w)).subtype
        (relativeIdeleRepresentation F K)) 2,
      (groupCohomology.map (MonoidHom.id (blockSubgroup (wf K) (wi K) (.inr w)))
          ((Rep.resFunctor (blockSubgroup (wf K) (wi K) (.inr w)).subtype).map
            (ideleQuotientCoefficients F K)) 2).hom x =
        (groupCohomology.map (blockSubgroup (wf K) (wi K) (.inr w)).subtype (𝟙 _) 2).hom
          (arithmeticClasses F K) := fun h =>
    TorusShaImage.exists_lift_of_card_eq_one _ (by rw [h]; exact Subgroup.card_bot)
  by_cases hw : w.IsReal
  · by_cases hc : (wi K w).IsComplex
    · have h : blockSubgroup (wf K) (wi K) (.inr w) =
          (realRestrictHom (PlaceEmbeddings.standard F) K w).range :=
        blockSubgroup_inr_real K w hw
      rw [h]
      exact TorusShaLift.exists_lift_real hreal _ K w hw hc
    · exact hbot (blockSubgroup_inr_eq_bot K w (InfinitePlace.isUnramified_iff.mpr
        (Or.inl (InfinitePlace.not_isComplex_iff_isReal.mp hc))))
  · exact hbot (blockSubgroup_inr_complex K w (InfinitePlace.not_isReal_iff_isComplex.mp hw))

section Homology

variable (X : Rep.{0} NormalizedTwoCocycle.CoefficientScalars.{0} (K ≃ₐ[F] K))

omit [NumberField F] [IsGalois F K] [NumberField K] in
theorem range_cores_congr {S T : Subgroup (K ≃ₐ[F] K)} (h : S = T) :
    (LinearMap.range (groupHomology.map S.subtype (𝟙 (Rep.res S.subtype X)) 1).hom).toAddSubgroup =
      (CharacterDuality.coresH1 X T).hom.toAddMonoidHom.range := by
  subst h
  exact LinearMap.range_toAddSubgroup _

omit [NumberField F] [IsGalois F K] [NumberField K] in
theorem range_cores_bot {S : Subgroup (K ≃ₐ[F] K)} (h : S = ⊥) :
    (LinearMap.range (groupHomology.map S.subtype (𝟙 (Rep.res S.subtype X)) 1).hom).toAddSubgroup =
      ⊥ := by
  subst h
  classical
  have hz := isZero_groupHomology_succ_of_subsingleton
    (Rep.res (⊥ : Subgroup (K ≃ₐ[F] K)).subtype X) 0
  rw [eq_bot_iff]
  rintro _ ⟨y, rfl⟩
  have hy : y = 0 := (ModuleCat.isZero_iff_subsingleton.mp hz).elim _ _
  rw [hy, map_zero]
  exact zero_mem _

theorem range_le_coresRange (i : HeightOneSpectrum (𝓞 F) ⊕ InfinitePlace F) :
    (LinearMap.range (groupHomology.map (blockSubgroup (wf K) (wi K) i).subtype
        (𝟙 (Rep.res (blockSubgroup (wf K) (wi K) i).subtype X)) 1).hom).toAddSubgroup ≤
      CharacterDuality.coresRange X (KerOneFiniteLevel.decomp K) := by
  unfold CharacterDuality.coresRange
  rcases i with v | w
  · rw [range_cores_congr K X (blockSubgroup_inl K v)]
    exact le_iSup (fun j => (CharacterDuality.coresH1 X
      (KerOneFiniteLevel.decomp K j)).hom.toAddMonoidHom.range) (Sum.inl v)
  · by_cases hw : w.IsReal
    · rw [range_cores_congr K X (blockSubgroup_inr_real K w hw)]
      exact le_iSup (fun j => (CharacterDuality.coresH1 X
        (KerOneFiniteLevel.decomp K j)).hom.toAddMonoidHom.range) (Sum.inr ⟨w, hw⟩)
    · rw [range_cores_bot K X
        (blockSubgroup_inr_complex K w (InfinitePlace.not_isReal_iff_isComplex.mp hw))]
      exact bot_le

/-- The corestrictions from the block subgroups span the same subgroup of first homology as
those from the decomposition subgroups of the standard embedding. -/
theorem iSup_range_cores_eq :
    (⨆ i, LinearMap.range (groupHomology.map (blockSubgroup (wf K) (wi K) i).subtype
        (𝟙 (Rep.res (blockSubgroup (wf K) (wi K) i).subtype X)) 1).hom).toAddSubgroup =
      CharacterDuality.coresRange X (KerOneFiniteLevel.decomp K) := by
  apply le_antisymm
  · intro x hx
    rw [Submodule.mem_toAddSubgroup] at hx
    exact Submodule.iSup_induction _ (motive := fun y => y ∈ CharacterDuality.coresRange X
      (KerOneFiniteLevel.decomp K)) hx (fun i y hy => range_le_coresRange K X i hy)
      (zero_mem _) (fun _ _ => add_mem)
  · unfold CharacterDuality.coresRange
    refine iSup_le fun j => ?_
    rcases j with v | ⟨w, hw⟩
    · rw [← range_cores_congr K X (blockSubgroup_inl K v)]
      exact Submodule.toAddSubgroup_mono (le_iSup (fun i => LinearMap.range
        (groupHomology.map (blockSubgroup (wf K) (wi K) i).subtype
          (𝟙 (Rep.res (blockSubgroup (wf K) (wi K) i).subtype X)) 1).hom) (Sum.inl v))
    · rw [← range_cores_congr K X (blockSubgroup_inr_real K w hw)]
      exact Submodule.toAddSubgroup_mono (le_iSup (fun i => LinearMap.range
        (groupHomology.map (blockSubgroup (wf K) (wi K) i).subtype
          (𝟙 (Rep.res (blockSubgroup (wf K) (wi K) i).subtype X)) 1).hom) (Sum.inr w))

end Homology

end Langlands.Stabilization.Elliptic.TorusShaPlaces
