import Langlands.Global.AdelicTruncatedEisensteinFamilyMainTermSplittingStatement
import Langlands.Global.AdelicReferenceIwasawaCompact
import Langlands.GroupScheme.Rational.StandardParabolicOrderProof

/-! # A maximal compact subgroup for the truncated Eisenstein families

This module constructs one maximal compact subgroup `K` of `G(𝔸_F)` that has, for the canonical
standard parabolic family of a maximal split torus, all the properties used by the main-term
splitting of Lapid's first limit argument (2011, §7, pp.323–324):

* `K` is a maximal compact subgroup of `G(𝔸_F)`;
* `P_0(𝔸_F) K = G(𝔸_F)` for the standard minimal parabolic `P_0`, and hence
  `P_S(𝔸_F) K = G(𝔸_F)` for every standard parabolic `P_S`;
* for every Siegel setup, `K ∩ P_0(𝔸_F)` commutes with the positive torus;
* for every standard Levi `M_J`, the inverse image of `K` in `M_J(𝔸_F)` is a maximal compact
  subgroup of `M_J(𝔸_F)`.

* `isIwasawaCompact_standardIndex`: Iwasawa for `P_0` gives Iwasawa for every `P_S`.
* `exists_mainTermSplittingCompact`: the existence of `K`. -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme AdelicGroupPoints AdelicSiegelFactors CoordinateCompactAssembly
  CoordinateCompactPatching ArthurTruncation

/-- An Iwasawa subgroup for the standard minimal parabolic `P_0` is an Iwasawa subgroup for every
standard parabolic `P_S`, `S ⊆ Δ_0`, since `P_0 ⊆ P_S`. -/
theorem isIwasawaCompact_standardIndex {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {i : T.toGrp ⟶ G} [Mono i.hom.hom.left] {ν : cocharacterLattice T}
    (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
    {K : Subgroup (AdelicGroupPoints F G)}
    (hK₀ : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
    (S : ArthurTruncation.StandardIndex hG hi ν) :
    IsIwasawaCompact (Standard.parabolicHom i ν S.roots) K := by
  have hS : S.roots ⊆ simpleRelativeRoots i ν := fun α hα =>
    (mem_simpleFinset hG hi).mp ((Finset.mem_powerset.mp S.property) hα)
  have hOrder : standardParabolic i ν ∅ ≤ standardParabolic i ν S.roots :=
    ((standardParabolicOrder F G hG T i hi ν hν).1 ∅ S.roots (Set.empty_subset _) hS).1.mp
      (Set.empty_subset _)
  let inc := (Standard.isRepresentedBy_parabolicHom i ν ∅).inclusionHom
    (Standard.isRepresentedBy_parabolicHom i ν S.roots) hOrder
  have hcomp : inc ≫ Standard.parabolicHom i ν S.roots = Standard.parabolicHom i ν ∅ :=
    SubgroupFunctor.IsRepresentedBy.inclusionHom_comp _ _ _
  exact IsIwasawaCompact.of_comp inc (hcomp.symm ▸ hK₀)

/-- **A maximal compact subgroup for the main-term splitting.** For the canonical standard
parabolic family `𝓕` of a maximal split torus `i : T → G` and a generic cocharacter `ν`, there
is a maximal compact subgroup `K` of `G(𝔸_F)` such that `P_0(𝔸_F) K = G(𝔸_F)`,
`P_S(𝔸_F) K = G(𝔸_F)` for every `S ⊆ Δ_0`, `K` is positive-torus compatible for every Siegel
setup of `T`, `i`, `ν`, and the inverse image of `K` in every standard Levi `M_J(𝔸_F)` of `𝓕` is a
maximal compact subgroup of `M_J(𝔸_F)`.

The construction is that of `StandardParabolicFamily.referenceIwasawaCompact`: a restricted
product of local compacts that are standard Levi compacts at every place and Levi-compatible
Iwasawa compacts at the archimedean places. The archimedean Levi compatibility gives the
positive-torus compatibility for all Siegel setups (`isPositiveTorusCompatible_coordinateSubgroup`). -/
theorem exists_mainTermSplittingCompact (F : Type) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom] [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom] (T : CommGroupScheme (Spec (CommRingCat.of F)))
    (i : T.toGrp ⟶ G) [Mono i.hom.hom.left] (ν : cocharacterLattice T)
    (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν) :
    let 𝓕 := StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
    ∃ K : Subgroup (AdelicGroupPoints F G),
      IsMaximalCompactSubgroup F G K ∧
      IsIwasawaCompact (Standard.parabolicHom i ν ∅) K ∧
      (∀ S : ArthurTruncation.StandardIndex hG hi ν,
        IsIwasawaCompact (Standard.parabolicHom i ν S.roots) K) ∧
      (∀ (T₀ : CommGroupScheme (Spec (CommRingCat.of F))) (j : T₀ ⟶ T),
        IsSiegelAlgebraicSetup F G T i ν T₀ j → IsPositiveTorusCompatible F G T i ν T₀ j K) ∧
      ∀ J : StandardIndex F G i ν, IsMaximalCompactSubgroup F (𝓕.M J)
        (K.comap (map F (𝓕.M J) G (𝓕.l J ≫ 𝓕.p J)).toMonoidHom) := by
  intro 𝓕
  let I := 𝓕.minimalIndex
  let good (v : Place F) (L : Subgroup (PlaceGroupPoints F G v)) : Prop :=
    match v with
    | .inl w => 𝓕.IsStandardLeviCompact (.inl w) L ∧
        InfinitePlaceGroupPoints.IsLeviCompatibleIwasawaCompact F G
          (𝓕.P I) (𝓕.p I) (𝓕.M I) (𝓕.l I) w L
    | .inr w => 𝓕.IsStandardLeviCompact (.inr w) L
  have hBT : Geometry.Building.BruhatTitsAvailabilityStatement.{0} :=
    Geometry.Building.bruhatTitsAvailabilityReduction
      (Geometry.Building.groupAxiomsExistenceReduction
        Geometry.Building.rootValuationBuildingConstruction
        Geometry.Building.rootGroupActionAxiom
        Geometry.Building.iwahoriDecompositionAxiom
        Geometry.Building.integralModelAxioms)
  have hex : ∀ v, ∃ L, good v L := by
    rintro (v | v)
    · exact InfinitePlaceGroupPoints.exists_standardLeviCompatibleCompact F G 𝓕 v
    · exact FinitePlaceGroupPoints.finitePlaceStandardLeviCompactReduction hBT F G 𝓕 v
  let K₀ := extendFinite F G (FiniteTypeIntegralFamily.subgroup F G)
  let Kloc := patchFamily good hex K₀
  have hlocal (v : Place F) : good v (Kloc v) := good_patchFamily good hex K₀ v
  have hstandard (v : Place F) : 𝓕.IsStandardLeviCompact v (Kloc v) := by
    cases v with
    | inl v => exact (hlocal (.inl v)).1
    | inr v => exact hlocal (.inr v)
  have heq : ∀ᶠ v : Place F in cofinite, Kloc v = K₀ v :=
    patchFamily_eventually_eq good hex K₀
      (eventually_place_of_finite F 𝓕.eventually_isStandardLeviCompact_integral)
  have hK := 𝓕.standardLeviCompact_of_coordinateFamily Kloc hstandard heq
  have hKarch : ∀ v : NumberField.InfinitePlace F,
      InfinitePlaceGroupPoints.IsLeviCompatibleIwasawaCompact F G
        (Standard.parabolicScheme i ν ∅) (Standard.parabolicHom i ν ∅)
        (Standard.leviScheme i ν ∅) (Standard.leviToParabolic i ν ∅) v (Kloc (.inl v)) :=
    fun v => (hlocal (.inl v)).2
  have hK₀ : IsIwasawaCompact (Standard.parabolicHom i ν ∅)
      (coordinateSubgroup (fun v => (atPlace F G v).toMonoidHom) Kloc) :=
    hK.1.isIwasawaCompact
  exact ⟨_, hK.1.1, hK₀, isIwasawaCompact_standardIndex hG hi hν hK₀,
    fun T₀ j hS => isPositiveTorusCompatible_coordinateSubgroup F G T i ν T₀ j hS Kloc hKarch,
    hK.2⟩

end Langlands.Global
