import Langlands.GroupScheme.Descent.DvrSymmetricTranslationOnComponent
import Langlands.AlgebraicGeometry.SmoothDvrSectionDensity
import Langlands.AlgebraicGeometry.DvrSmoothening.Reduction
import Langlands.AlgebraicGeometry.Modules.TensorPowerDistributivity

/-! # Symmetric translation powers for affine parameter opens over a strictly Henselian DVR -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory CategoryTheory.Limits TopologicalSpace
  CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open scoped CategoryTheory.MonObj
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.Picard
open Langlands.AlgebraicGeometry.PointTopology Langlands.Scheme.Modules

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2000000

namespace Langlands.GroupScheme.SymmetricTranslationFamily

local notation "Pic" => LineBundle.IsoClasses pullbackTensorComparisonIsIso
local notation "pull" => LineBundle.pullbackHom pullbackTensorComparisonIsIso
local notation "cls" => LineBundle.isoClass pullbackTensorComparisonIsIso

private theorem exists_pow_atSection_eq_one_on_genericComponent
    (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (G : GroupScheme (Spec (CommRingCat.of R)))
    (X A : Over (Spec (CommRingCat.of R)))
    [Smooth X.hom] [QuasiCompact X.hom] [QuasiSeparated X.hom]
    [IsSeparated A.hom] [LocallyOfFiniteType A.hom] [GeometricallyIntegral A.hom]
    (hx : ∀ y : X.left, X.hom y ≠ IsLocalRing.closedPoint R)
    (v : X ⟶ G.X) (i : A ⟶ G.X)
    (e a : RationalPoint R A) (he : e ≫ i = η[G.X]) (L : LineBundle G.X.left) :
    ∃ n : ℕ, 0 < n ∧ pull (atSection X A a).left (familyClass G v i (cls L)) ^ n = 1 := by
  let S := Spec (CommRingCat.of R)
  let K := FractionRing R
  let B := Spec (CommRingCat.of K)
  let β : B ⟶ S := Spec.algebraMap R K
  have : IsOpenImmersion β := isOpenImmersion_spec_fractionRing_of_dvr R K
  have hη (t : B) : β t = (⊥ : PrimeSpectrum R) :=
    PrimeSpectrum.ext (DvrSmoothening.specMap_algebraMap_fraction_apply K t)
  have hr : Set.range X.hom ⊆ Set.range β := by
    rintro _ ⟨y, rfl⟩
    refine ⟨IsLocalRing.closedPoint K, (hη _).trans ?_⟩
    exact ((SmoothDvrAffineOpenGeometry.point_eq_generic_or_closed R (X.hom y)).resolve_right (hx y)).symm
  let p := IsOpenImmersion.lift β X.hom hr
  have hp : p ≫ β = X.hom := IsOpenImmersion.lift_fac β X.hom hr
  have hs : IsPullback (𝟙 X.left) p X.hom β :=
    IsPullback.of_horiz_isIso_mono ⟨(Category.id_comp _).trans hp.symm⟩
  let Z : Over B := Over.mk p
  have : Smooth Z.hom := MorphismProperty.of_isPullback (P := @Smooth) hs inferInstance
  have : QuasiCompact Z.hom := MorphismProperty.of_isPullback (P := @QuasiCompact) hs inferInstance
  have : QuasiSeparated Z.hom := MorphismProperty.of_isPullback (P := @QuasiSeparated) hs inferInstance
  let f := β ≫ a.left
  have hf : f ≫ A.hom = β := by
    change (β ≫ a.left) ≫ A.hom = β
    rw [Category.assoc, Over.w a]
    exact Category.comp_id β
  let w : (Over.map β).obj Z ⟶ space X A :=
    Over.homMk (atSection X A a).left ((Over.w (atSection X A a)).trans hp.symm)
  have hw : w.left ≫ (parameter X A).left = Z.hom ≫ f := by
    change (atSection X A a).left ≫ (parameter X A).left = p ≫ β ≫ a.left
    rw [← Category.assoc, hp]
    exact congrArg Over.Hom.left (atSection_parameter a)
  exact exists_pow_pullback_eq_one_of_field G K β i e he v L f hf Z w hw

/-- The symmetric translation power identity for sections of an affine
parameter scheme with geometrically integral fibres and a lift of the unit. -/
theorem exists_symmetricTranslationPower_of_affineParameter
    (R : Type u) [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    [HenselianLocalRing R] [IsSepClosed (IsLocalRing.ResidueField R)]
    (G : GroupScheme (Spec (CommRingCat.of R)))
    [Smooth G.X.hom] [IsSeparated G.X.hom] [QuasiCompact G.X.hom]
    (A : Over (Spec (CommRingCat.of R))) [IsAffine A.left] [Smooth A.hom]
    [GeometricallyIntegral A.hom] (i : A ⟶ G.X)
    (e a : RationalPoint R A) (he : e ≫ i = η[G.X]) (L : LineBundle G.X.left) :
    let t := GrpObj.mulRight (a ≫ i)
    ∃ n : ℕ, 0 < n ∧ Nonempty
      (Langlands.Scheme.Modules.tensorObj (tensorPow ((LineBundle.pullback t.hom.left).obj L).obj n)
        (tensorPow ((LineBundle.pullback t.inv.left).obj L).obj n) ≅ tensorPow L.obj (n + n)) := by
  let t := GrpObj.mulRight (a ≫ i)
  let Lp := (LineBundle.pullback t.hom.left).obj L
  let Lm := (LineBundle.pullback t.inv.left).obj L
  let c : Pic G.X.left := pull t.hom.left (cls L) * pull t.inv.left (cls L) / (cls L) ^ (2 : ℕ)
  have : IsLocallyNoetherian G.X.left := LocallyOfFiniteType.isLocallyNoetherian G.X.hom
  have : CompactSpace G.X.left := QuasiCompact.compactSpace_of_compactSpace G.X.hom
  have : IsNoetherian G.X.left := {}
  let hX := SmoothDvrCodimensionOneOpen.isDomain_stalk R G.X.hom
  let U := integralComponentOpen G.X.left hX
  have : Finite (irreducibleComponents G.X.left) :=
    NoetherianSpace.finite_irreducibleComponents.to_subtype
  have hcomp (C : irreducibleComponents G.X.left) :
      ∃ n : ℕ, 0 < n ∧ pull (U C).ι c ^ n = 1 := by
    let X := Over.mk ((U C).ι ≫ G.X.hom)
    let v : X ⟶ G.X := Over.homMk (U C).ι rfl
    have : IsIntegral X.left := isIntegral_integralComponentOpen G.X.left hX C
    have : NoetherianSpace X.left := (U C).ι.isEmbedding.isInducing.noetherianSpace
    have : Smooth X.hom := inferInstanceAs (Smooth ((U C).ι ≫ G.X.hom))
    have : IsSeparated X.hom := inferInstanceAs (IsSeparated ((U C).ι ≫ G.X.hom))
    have : QuasiCompact X.hom := inferInstanceAs (QuasiCompact ((U C).ι ≫ G.X.hom))
    have hclass : pull (atSection X A a).left (familyClass G v i (cls L)) =
        pull (U C).ι c := by
      rw [pullback_atSection]
      simp only [c, t, map_div, map_mul, map_pow,
        LineBundle.pullbackHom_comp pullbackTensorComparisonIsIso, Over.comp_left,
        v, Over.homMk_left, X, Over.mk_left]
    rw [← hclass]
    by_cases h : ∃ y : X.left, X.hom y = IsLocalRing.closedPoint R
    · obtain ⟨z, hz, _, _⟩ := exists_section_with_generic_and_closed_mem X.hom ⊤ ⊤
        ⟨genericPoint X.left, trivial⟩ (by simpa only [Opens.mem_top, true_and] using h)
      exact exists_pow_atSection_eq_one_over_dvr R G X A (Over.homMk z hz) v i e a he L
    · exact exists_pow_atSection_eq_one_on_genericComponent R G X A (fun y hy ↦ h ⟨y, hy⟩)
        v i e a he L
  obtain ⟨n, hn, hpow⟩ := LineBundle.exists_pow_eq_one_of_disjoint_openCover U
    (LineBundle.isOpenCover_integralComponentOpen hX)
    (LineBundle.pairwiseDisjoint_integralComponentOpen hX) c hcomp
  have hcmp : (cls Lp * cls Lm) ^ n = ((cls L) ^ (2 : ℕ)) ^ n :=
    eq_of_div_eq_one ((div_pow _ _ n).symm.trans hpow)
  let P := LineBundle.tensor pullbackTensorComparisonIsIso Lp Lm
  let Q := LineBundle.tensor pullbackTensorComparisonIsIso L L
  let Pn : LineBundle G.X.left := ⟨tensorPow P.obj n, tensorPow_isLocallyFreeRankOne _ P n⟩
  let Qn : LineBundle G.X.left := ⟨tensorPow Q.obj n, tensorPow_isLocallyFreeRankOne _ Q n⟩
  have hh : cls Pn = cls Qn := by
    change cls (⟨tensorPow P.obj n, _⟩ : LineBundle G.X.left) =
      cls (⟨tensorPow Q.obj n, _⟩ : LineBundle G.X.left)
    simpa only [Langlands.AbelianScheme.isoClass_tensorPow, P, Q, LineBundle.isoClass_tensor, pow_two]
      using hcmp
  obtain ⟨j⟩ := LineBundle.isoClass_eq_iff.mp hh
  refine ⟨n, hn, ⟨(tensorPowTensorIso Lp.obj Lm.obj n).symm ≪≫
    (LineBundle.forget _).mapIso j ≪≫ tensorPowTensorIso L.obj L.obj n ≪≫
    tensorPowAddIso L.obj n n⟩⟩

end Langlands.GroupScheme.SymmetricTranslationFamily
