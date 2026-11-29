import Langlands.Global.AdelicSpaceProperStabilizationStatement
import Langlands.Global.AdelicSpaceSpreadProperMapProof
import Langlands.Global.AdelicSpaceStageComparison
import Langlands.AlgebraicGeometry.AlgebraicSpace.AffineTargetFamilyBaseChange

/-! # Compactness and stabilization for proper algebraic spaces -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Topology
open _root_.AlgebraicGeometry
open Langlands.AlgebraicGeometry (AlgebraicSpace)
open Langlands.AlgebraicGeometry.AlgebraicSpace

namespace Langlands.Global

open AdelicSpacePointStagesProof AdelicSpacePointsProof

private theorem base_isSeparated (R : Type u) [CommRing R] :
    IsSeparated ((schemeToSpace (Spec (CommRingCat.of R))).obj (Over.mk (𝟙 _))) := by
  apply relative_diag_schemeYoneda @_root_.AlgebraicGeometry.IsClosedImmersion
  change _root_.AlgebraicGeometry.IsClosedImmersion
    (pullback.diagonal (𝟙 (Spec (CommRingCat.of R))))
  infer_instance

private theorem base_finiteType (R : Type u) [CommRing R] :
    FiniteTypeOverRing R ((schemeToSpace (Spec (CommRingCat.of R))).obj (Over.mk (𝟙 _))) := by
  apply HasAtlasProperty.of_scheme
  change LocallyOfFiniteType (𝟙 (Spec (CommRingCat.of R))) ∧
    QuasiCompact (𝟙 (Spec (CommRingCat.of R)))
  exact ⟨inferInstance, inferInstance⟩

private theorem base_points_subsingleton (R A : Type u) [CommRing R] [CommRing A]
    [Algebra R A] :
    Subsingleton (RingPoints R ((schemeToSpace (Spec (CommRingCat.of R))).obj (Over.mk (𝟙 _))) A) :=
  ⟨fun x y => (schemeRingPointsEquiv R _ A).injective
      (Over.mkIdTerminal.hom_ext (schemeRingPointsEquiv R _ A x) (schemeRingPointsEquiv R _ A y))⟩

private theorem exists_stage_homeomorph {I : Type u} [Preorder I] [Nonempty I]
    (directed : Directed (· ≤ ·) (id : I → I))
    {A : Type (u + 1)} [TopologicalSpace A] [CompactSpace A]
    {B : I → Type (u + 1)} [∀ i, TopologicalSpace (B i)]
    (stage : ∀ i, B i → A) (embedding : ∀ i, IsOpenEmbedding (stage i))
    (cover : ∀ x, ∃ i y, stage i y = x) (mono : Monotone fun i => Set.range (stage i)) :
    ∃ i, ∀ j, i ≤ j → IsHomeomorph (stage j) := by
  obtain ⟨i, hi⟩ := isCompact_univ.elim_directed_cover
    (fun j => Set.range (stage j)) (fun j => (embedding j).isOpen_range)
    (fun x _ => by
      obtain ⟨j, y, rfl⟩ := cover x
      exact Set.mem_iUnion.mpr ⟨j, y, rfl⟩)
    (fun j k => by
      obtain ⟨l, hj, hk⟩ := directed j k
      exact ⟨l, mono hj, mono hk⟩)
  exact ⟨i, fun j hij => isHomeomorph_iff_isEmbedding_surjective.mpr
    ⟨(embedding j).isEmbedding, fun x => mono hij (hi (Set.mem_univ x))⟩⟩

/-- Apply properness to the structural morphism and compactness to the directed stage cover. -/
theorem curvePlaceSpaceProperStabilization : CurvePlaceSpaceProperStabilizationStatement.{u} := by
  intro k F _ _ _ _ _ _ _ S hS X hX hft Y e hp
  let R := curvePlaceSIntegers k F S
  let Z := (schemeToSpace (Spec (CommRingCat.of R))).obj (Over.mk (𝟙 _))
  let W := (schemeToSpace (Spec (CommRingCat.of F))).obj (Over.mk (𝟙 _))
  let f : curvePlaceSpaceGenericFiber k F S Z ≅ W :=
    (restrictedBaseIso (Spec.map (CommRingCat.ofHom R.subtype))).symm
  let := curvePlaceSpaceSpreadTopology k F S X Y e
  let := curvePlaceSpaceSpreadTopology k F S Z W f
  let := curvePlaceSpaceAdelePointTopology k F S X
  let _ (T : AdelicLevelIndexAbove S) := curvePlaceSpaceStageTopology k F S X T
  let : Subsingleton (CurvePlaceSpaceFieldAdelePoints k F W) :=
    base_points_subsingleton F (CurvePlaceAdeleRing k F)
  have hmap := adelicSpaceSpreadProperMap.1 k F S S hS hS X Z hX hft
    (base_isSeparated R) (base_finiteType R) Y W e f (structuralMorphism Y) hp
  have hc : CompactSpace (CurvePlaceSpaceFieldAdelePoints k F Y) :=
    isCompact_univ_iff.mp (by simpa only [Set.preimage_univ]
      using hmap.isCompact_preimage isCompact_univ)
  let comparison := curvePlaceSpaceSpreadHomeomorph k F S X Y e
  let : CompactSpace (CurvePlaceSpaceAdelePoints k F S X) :=
    @Homeomorph.compactSpace _ _ _ _ hc comparison.symm
  obtain ⟨cover, embedding, _⟩ := adelicSpacePointTopology.1.1 k F S hS X hX hft
  have mono : Monotone (fun T => Set.range (curvePlaceSpaceStageMap k F S X T)) := by
    rintro T U hTU _ ⟨p, rfl⟩
    exact ⟨RingPoints.changeRing (curvePlaceAdeleLevelOverMap k F S hTU).hom p,
      curve_stageMap_transition k F S hTU p⟩
  obtain ⟨T, hT⟩ := exists_stage_homeomorph (isDirected_levelIndex S).directed
    (curvePlaceSpaceStageMap k F S X) embedding cover mono
  exact ⟨hc, T, fun U hTU => comparison.isHomeomorph.comp (hT U hTU)⟩

/-- The compactness and stage argument for number fields includes the infinite factors. -/
theorem numberFieldSpaceProperStabilization :
    NumberFieldSpaceProperStabilizationStatement.{u} := by
  intro K _ _ S X hX hft Y e hp
  let R := (S : Set (FinitePlace K)).integer K
  let Z := (schemeToSpace (Spec (CommRingCat.of R))).obj (Over.mk (𝟙 _))
  let W := (schemeToSpace (Spec (CommRingCat.of K))).obj (Over.mk (𝟙 _))
  let f : numberFieldSpaceGenericFiber K S Z ≅ W :=
    (restrictedBaseIso (Spec.map (CommRingCat.ofHom R.toSubring.subtype))).symm
  let := numberFieldSpaceSpreadTopology K S X Y e
  let := numberFieldSpaceSpreadTopology K S Z W f
  let := numberFieldSpaceAdelePointTopology K S X
  let _ (T : AdelicLevelIndexAbove S) := numberFieldSpaceStageTopology K S X T
  let : Subsingleton (NumberFieldSpaceFieldAdelePoints K W) := base_points_subsingleton K (Adeles K)
  have hmap := adelicSpaceSpreadProperMap.2 K S S X Z hX hft
    (base_isSeparated R) (base_finiteType R) Y W e f (structuralMorphism Y) hp
  have hc : CompactSpace (NumberFieldSpaceFieldAdelePoints K Y) :=
    isCompact_univ_iff.mp (by simpa only [Set.preimage_univ]
      using hmap.isCompact_preimage isCompact_univ)
  let comparison := numberFieldSpaceSpreadHomeomorph K S X Y e
  let : CompactSpace (NumberFieldSpaceAdelePoints K S X) :=
    @Homeomorph.compactSpace _ _ _ _ hc comparison.symm
  obtain ⟨cover, embedding, _⟩ := adelicSpacePointTopology.2.1 K S X hX hft
  have mono : Monotone (fun T => Set.range (numberFieldSpaceStageMap K S X T)) := by
    rintro T U hTU _ ⟨p, rfl⟩
    exact ⟨RingPoints.changeRing (numberFieldAdeleLevelOverMap K S hTU).hom p,
      numberField_stageMap_transition K S hTU p⟩
  obtain ⟨T, hT⟩ := exists_stage_homeomorph (isDirected_levelIndex S).directed
    (numberFieldSpaceStageMap K S X) embedding cover mono
  exact ⟨hc, T, fun U hTU => comparison.isHomeomorph.comp (hT U hTU)⟩

/-- Compactness and eventual stabilization in both global-field characteristics. -/
theorem adelicSpaceProperStabilization : AdelicSpaceProperStabilizationStatement.{u} :=
  ⟨curvePlaceSpaceProperStabilization, numberFieldSpaceProperStabilization⟩

end Langlands.Global
