import Langlands.GroupScheme.Rational.NumberFieldQuasiSplitTypeE6CyclotomicReduction
import Langlands.GroupScheme.Rational.NumberFieldQuasiSplitTypeE6OuterReduction
import Langlands.GroupScheme.Rational.NumberFieldTorusCyclotomicSplittingProof
import Langlands.GroupScheme.Rational.NumberFieldTypeE6InnerPrimeCoverVanishing
import Langlands.GroupScheme.Rational.TypeE6MaximalTorusCocycleOrder

/-! # Cyclotomic descent for quasi-split inner type `E₆` -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry NumberField

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false

private theorem hasSplitMaximalTorus_baseChange
    (F E : Type u) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [FiniteDimensional F E] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [Smooth G.X.hom] (h : HasSplitMaximalTorus G) :
    HasSplitMaximalTorus ((GroupScheme.baseChange (algebraBaseMap F E)).obj G) := by
  obtain ⟨T, t, hT, ht⟩ := h
  let b := algebraBaseMap F E
  let TE := (CommGroupScheme.baseChange b).obj T
  exact ⟨TE, (GroupScheme.baseChange b).map t, hT.baseChange b,
    (maximalTorusBaseChange F E G T t ht.1 ht.2.1).mp ht⟩

/-- For quasi-split inner `E₆` over totally complex number fields, vanishing on
Galois covers of degree two and three implies vanishing on all finite Galois covers. -/
def NumberFieldQuasiSplitInnerTypeE6CyclotomicReductionStatement : Prop :=
  NumberFieldTotallyComplexQuasiSplitInnerTypeE6PrimeCoverStatement.{u} →
    NumberFieldTotallyComplexQuasiSplitInnerTypeE6VanishingStatement.{u}

theorem numberFieldQuasiSplitInnerTypeE6CyclotomicReduction :
    NumberFieldQuasiSplitInnerTypeE6CyclotomicReductionStatement.{u} := by
  intro hPrime F _ _ hF G _ _ d e hsc habs hcart hqs hinner L _ _ _ _ ξ
  let : Smooth G.X.hom := hsc.isSemisimple.isConnectedReductive.smooth
  have hstar (σ : SeparableClosure F ≃ₐ[F] SeparableClosure F) : d.pinning.starAction σ = 1 := by
    apply Subtype.ext
    apply StarActionIndependence.equiv_ext_of_weightMap
    exact d.pinning.starAction_weight_of_inner hsc (fun τ a => congrArg Subtype.val (hinner τ a)) σ
  have hsplit := (quasiSplitStarCriterion F G hqs d.pinning).mpr hstar
  refine numberFieldQuasiSplitTypeE6CyclotomicReduction_of_baseChange
    (fun _ _ _ H => HasSplitMaximalTorus H) hasSplitMaximalTorus_baseChange
    typeE6MaximalTorusCocycleOrder numberFieldTorusCocycleCyclotomicSplitting ?_
    F hF G d e hsc habs hcart hqs hsplit L ξ
  intro K _ _ hK H _ _ dH eH hc _ hcartH hq hsplitH K' _ _ _ _ hs z
  let : Smooth H.X.hom := hc.isSemisimple.isConnectedReductive.smooth
  have hstarH := (quasiSplitStarCriterion K H hq dH.pinning).mp hsplitH
  have hinnerH (σ : SeparableClosure K ≃ₐ[K] SeparableClosure K) (a : dH.Vertex) :
      dH.star σ a = a := by
    apply Subtype.ext
    change (dH.pinning.starAction σ).val.indexEquiv a.val = a.val
    rw [hstarH σ]
    rfl
  exact hPrime K hK H dH eH hc hq hcartH hinnerH K' hs z

/-- Trialitarian `D₄` isotropy over totally complex number fields supplies
the cubic branch and hence vanishing for split simply connected `E₆`. -/
theorem numberFieldTotallyComplexQuasiSplitInnerTypeE6Vanishing_of_trialitarian
    (h : NumberFieldTotallyComplexTrialitarianTypeD4IsotropyStatement.{u}) :
    NumberFieldTotallyComplexQuasiSplitInnerTypeE6VanishingStatement.{u} :=
  numberFieldQuasiSplitInnerTypeE6CyclotomicReduction
    (numberFieldTotallyComplexInnerTypeE6PrimeCoverVanishing_of_cubicSplitIsotropy
      (numberFieldTotallyComplexTypeE6CubicSplitIsotropy_of_trialitarian h))

end Langlands.GroupScheme
