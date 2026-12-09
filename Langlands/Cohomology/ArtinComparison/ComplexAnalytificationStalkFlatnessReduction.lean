import Langlands.Cohomology.ArtinComparison.ClosedImmersionVanishingGerms
import Langlands.Cohomology.ArtinComparison.ComplexHolomorphicGerms
import Langlands.Cohomology.ArtinComparison.ComplexHolomorphicOpenImmersion
import StacksFrontier.AlgebraicGeometry.RingedSpace.Flat
import StacksFrontier.RingTheory.ColimitPresentation.FinitePresentation

/-! # Flatness of complex analytification on open and closed subspaces -/

noncomputable section

open AlgebraicGeometry CategoryTheory Filter Opposite TopologicalSpace Topology
open Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Cohomology.ArtinComparison

variable {X Y : Over (Spec (.of ℂ))}

private abbrev algebraicStalkTransport (i : X ⟶ Y) (x : complexPoints X) :
    Y.left.presheaf.stalk (complexPointToScheme Y (complexPointMap i x)) ⟶
      Y.left.presheaf.stalk (i.left (complexPointToScheme X x)) :=
  eqToHom (congrArg Y.left.presheaf.stalk (complexPointToScheme_complexPointMap i x))

private def algebraicStalkMap (i : X ⟶ Y) (x : complexPoints X) :
    Y.left.presheaf.stalk (complexPointToScheme Y (complexPointMap i x)) ⟶
      X.left.presheaf.stalk (complexPointToScheme X x) :=
  algebraicStalkTransport i x ≫ i.left.stalkMap (complexPointToScheme X x)

private abbrev holomorphicStalkMap (i : X ⟶ Y) (x : complexPoints X) :
    (complexHolomorphicPresheaf Y).stalk (complexPointMap i x) ⟶
      (complexHolomorphicPresheaf X).stalk x :=
  (complexRingedSpaceMap i).hom.stalkMap x

private abbrev analytificationStalkMap (X : Over (Spec (.of ℂ))) (x : complexPoints X) :
    X.left.presheaf.stalk (complexPointToScheme X x) ⟶
      (complexHolomorphicPresheaf X).stalk x :=
  (complexAnalytificationMap X).hom.stalkMap x

private theorem germ_eqToHom_apply {Z : Scheme} {z z' : Z} (h : z = z')
    {U : Z.Opens} (hz : z ∈ U) (s : Γ(Z, U)) :
    (eqToHom (congrArg Z.presheaf.stalk h))
      (Z.presheaf.germ U z hz s) = Z.presheaf.germ U z' (h ▸ hz) s := by
  subst z'
  simp

private theorem algebraicStalkMap_germ (i : X ⟶ Y) (x : complexPoints X)
    {U : Y.left.Opens} (hx : complexPointMap i x ∈ complexZariskiOpen Y U)
    (s : Γ(Y.left, U)) :
    algebraicStalkMap i x (Y.left.presheaf.germ U
      (complexPointToScheme Y (complexPointMap i x)) hx s) =
    X.left.presheaf.germ (i.left ⁻¹ᵁ U) (complexPointToScheme X x)
      (show i.left (complexPointToScheme X x) ∈ U from by
        rw [← complexPointToScheme_complexPointMap]
        exact hx) (i.left.app U s) := by
  rw [algebraicStalkMap, ConcreteCategory.comp_apply, algebraicStalkTransport]
  erw [germ_eqToHom_apply (complexPointToScheme_complexPointMap i x) hx s,
    Scheme.Hom.germ_stalkMap_apply i.left U (complexPointToScheme X x)]

private theorem analytificationStalkMap_comm (i : X ⟶ Y) (x : complexPoints X) :
    algebraicStalkMap i x ≫ analytificationStalkMap X x =
      analytificationStalkMap Y (complexPointMap i x) ≫ holomorphicStalkMap i x := by
  apply ConcreteCategory.hom_ext
  intro t
  obtain ⟨U, hx, s, rfl⟩ := Y.left.presheaf.exists_germ_eq t
  simp only [ConcreteCategory.comp_apply]
  erw [algebraicStalkMap_germ i x hx s]
  apply complexHolomorphicStalkToGerm_injective x
  erw [complexHolomorphicStalkToGerm_analytification x _ (i.left.app U s),
    complexHolomorphicStalkToGerm_stalkMap,
    complexHolomorphicStalkToGerm_analytification (complexPointMap i x) hx s]
  exact (Germ.coe_eq.mpr (Eventually.of_forall (complexLocalValue_map i U s))).symm

private theorem holomorphicStalkMap_surjective_of_closedImmersion (i : X ⟶ Y)
    [IsClosedImmersion i.left] (x : complexPoints X) :
    Function.Surjective (holomorphicStalkMap i x) := by
  intro t
  obtain ⟨f, hf, ht⟩ := exists_isComplexAnalyticAt_stalkToGerm t
  obtain ⟨g, hg, heg⟩ := hf.exists_closedImmersion_extension i
  obtain ⟨s, hs⟩ := hg.exists_stalkToGerm
  refine ⟨s, complexHolomorphicStalkToGerm_injective x ?_⟩
  erw [complexHolomorphicStalkToGerm_stalkMap i x s, hs, ht]
  exact Germ.coe_eq.mpr heg

private theorem ker_holomorphicStalkMap_of_vanishingGerms
    (hNS : ClosedImmersionVanishingGermsStatement) (i : X ⟶ Y)
    [IsReduced X.left] [LocallyOfFiniteType Y.hom] [IsClosedImmersion i.left]
    (x : complexPoints X) :
    RingHom.ker (holomorphicStalkMap i x).hom =
      (RingHom.ker (algebraicStalkMap i x).hom).map
        (analytificationStalkMap Y (complexPointMap i x)).hom := by
  apply le_antisymm
  · intro s hs
    rw [RingHom.mem_ker] at hs
    let y := complexPointMap i x
    obtain ⟨f, hf, hfs⟩ := exists_isComplexAnalyticAt_stalkToGerm s
    have hcomp := congrArg (complexHolomorphicStalkToGerm x) hs
    erw [complexHolomorphicStalkToGerm_stalkMap i x s, hfs, map_zero] at hcomp
    have hzero : (f ∘ complexPointMap i) =ᶠ[𝓝 x] (0 : complexPoints X → ℂ) :=
      Germ.coe_eq.mp hcomp
    have hi : IsClosedEmbedding (complexPointMap i) :=
      isClosedEmbedding_schemeClosedPointMap ℂ (S := ℂ) i
    change (∀ᶠ z in 𝓝 x, f (complexPointMap i z) = 0) at hzero
    rw [hi.isInducing.nhds_eq_comap, Filter.eventually_comap] at hzero
    have hvan : ∀ᶠ z in 𝓝 y, z ∈ Set.range (complexPointMap i) → f z = 0 := by
      filter_upwards [hzero] with z hz
      rintro ⟨w, rfl⟩
      exact hz w rfl
    obtain ⟨U, hyU, n, a, g, ha, hg, hsum⟩ := hNS X Y i inferInstance f y hf hvan
    let b (k : Fin n) := Y.left.presheaf.germ U (complexPointToScheme Y y) hyU (a k)
    let v := analytificationStalkMap Y y
    choose c hc using fun k => (hg k).exists_stalkToGerm
    have ht : s = ∑ k, c k * v (b k) := by
      apply complexHolomorphicStalkToGerm_injective y
      rw [hfs, map_sum]
      convert (Germ.coe_eq.mpr hsum) using 1
      have hsumFun : (∑ k, g k * complexLocalValue Y U (a k) : complexPoints Y → ℂ) =
          fun z => ∑ k, g k z * complexLocalValue Y U (a k) z := by
        funext z
        simp
      rw [← hsumFun]
      change (∑ k, complexHolomorphicStalkToGerm y (c k * v (b k))) =
        Germ.coeRingHom (𝓝 y) (∑ k, g k * complexLocalValue Y U (a k))
      rw [map_sum]
      apply Finset.sum_congr rfl
      intro k _
      rw [map_mul, hc k, map_mul]
      congr 1
      exact complexHolomorphicStalkToGerm_analytification y hyU (a k)
    rw [ht]
    apply Ideal.sum_mem
    intro k _
    apply Ideal.mul_mem_left
    apply Ideal.mem_map_of_mem
    rw [RingHom.mem_ker]
    change algebraicStalkMap i x (Y.left.presheaf.germ U (complexPointToScheme Y y)
      hyU (a k)) = 0
    erw [algebraicStalkMap_germ i x hyU (a k), ha k, map_zero]
  · apply Ideal.map_le_iff_le_comap.mpr
    intro s hs
    change algebraicStalkMap i x s = 0 at hs
    change holomorphicStalkMap i x (analytificationStalkMap Y (complexPointMap i x) s) = 0
    calc
      _ = analytificationStalkMap X x (algebraicStalkMap i x s) :=
        (ConcreteCategory.congr_hom (analytificationStalkMap_comm i x) s).symm
      _ = 0 := by rw [hs]; exact map_zero (analytificationStalkMap X x).hom

/-- For a closed immersion of a reduced complex scheme, the analytic Nullstellensatz
identifies the analytic quotient on stalks with base change of the algebraic quotient. -/
theorem complexAnalytification_isFlat_of_closedImmersion
    (hNS : ClosedImmersionVanishingGermsStatement) (i : X ⟶ Y)
    [IsReduced X.left] [LocallyOfFiniteType Y.hom] [IsClosedImmersion i.left]
    (hY : IsFlat (complexAnalytificationMap Y)) : IsFlat (complexAnalytificationMap X) := by
  intro x
  have hp : Function.Surjective (algebraicStalkMap i x).hom :=
    (i.left.stalkMap_surjective _).comp
      (ConcreteCategory.bijective_of_isIso (algebraicStalkTransport i x)).surjective
  have hπ := holomorphicStalkMap_surjective_of_closedImmersion i x
  have hpout := Stacks.ColimitPresentation.FiniteStage.isPushout_of_surjective _ _ _ _
    (analytificationStalkMap_comm i x) hp hπ
    (ker_holomorphicStalkMap_of_vanishingGerms hNS i x)
  exact MorphismProperty.IsStableUnderCobaseChange.of_isPushout
    (P := CommRingCat.flat) hpout (hY (complexPointMap i x))

private theorem holomorphicStalkMap_bijective_of_openImmersion (i : X ⟶ Y)
    [IsOpenImmersion i.left] (x : complexPoints X) :
    Function.Bijective (holomorphicStalkMap i x) := by
  let j := complexPointMap i
  have hj : IsOpenEmbedding j := isOpenEmbedding_schemePointMap ℂ ℂ i
  refine ⟨?_, ?_⟩
  · intro s t hst
    obtain ⟨f, -, hs⟩ := exists_isComplexAnalyticAt_stalkToGerm s
    obtain ⟨g, -, ht⟩ := exists_isComplexAnalyticAt_stalkToGerm t
    have hcomp := congrArg (complexHolomorphicStalkToGerm x) hst
    erw [complexHolomorphicStalkToGerm_stalkMap i x s,
      complexHolomorphicStalkToGerm_stalkMap i x t, hs, ht] at hcomp
    have he : f ∘ j =ᶠ[𝓝 x] g ∘ j := Germ.coe_eq.mp hcomp
    apply complexHolomorphicStalkToGerm_injective (j x)
    rw [hs, ht]
    exact Germ.coe_eq.mpr (hj.map_nhds_eq x ▸ he)
  · intro t
    obtain ⟨f, hf, ht⟩ := exists_isComplexAnalyticAt_stalkToGerm t
    let g := Function.extend j f 0
    have hg : g ∘ j = f := Function.extend_comp hj.injective _ _
    have hg' : IsComplexAnalyticAt g (j x) :=
      IsComplexAnalyticAt.of_openImmersion_pullback i (hg.symm ▸ hf)
    obtain ⟨s, hs⟩ := hg'.exists_stalkToGerm
    refine ⟨s, complexHolomorphicStalkToGerm_injective x ?_⟩
    erw [complexHolomorphicStalkToGerm_stalkMap i x s, hs, ht]
    exact congrArg (Germ.coeRingHom (𝓝 x)) hg

/-- Passing to an open immersion preserves and reflects flatness of the analytification
map at the point, since both horizontal maps of stalks are isomorphisms. -/
theorem complexAnalytification_isFlatAt_iff_of_openImmersion (i : X ⟶ Y)
    [IsOpenImmersion i.left] (x : complexPoints X) :
    IsFlatAt (complexAnalytificationMap Y) (complexPointMap i x) ↔
      IsFlatAt (complexAnalytificationMap X) x := by
  have hp : Function.Bijective (algebraicStalkMap i x).hom :=
    (ConcreteCategory.bijective_of_isIso (i.left.stalkMap (complexPointToScheme X x))).comp
      (ConcreteCategory.bijective_of_isIso (algebraicStalkTransport i x))
  have hπ := holomorphicStalkMap_bijective_of_openImmersion i x
  have he := congrArg CommRingCat.Hom.hom (analytificationStalkMap_comm i x)
  change (((complexAnalytificationMap X).hom.stalkMap x).hom.comp
    (algebraicStalkMap i x).hom) =
      (((complexRingedSpaceMap i).hom.stalkMap x).hom.comp
        ((complexAnalytificationMap Y).hom.stalkMap (complexPointMap i x)).hom) at he
  calc
    _ ↔ ((holomorphicStalkMap i x).hom.comp
        (analytificationStalkMap Y (complexPointMap i x)).hom).Flat :=
      (RingHom.Flat.comp_iff_of_bijective_left hπ).symm
    _ ↔ ((analytificationStalkMap X x).hom.comp (algebraicStalkMap i x).hom).Flat :=
      Iff.of_eq (congrArg RingHom.Flat he.symm)
    _ ↔ _ := RingHom.Flat.comp_iff_of_bijective_right hp

end Langlands.Cohomology.ArtinComparison
