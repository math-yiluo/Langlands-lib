import Langlands.Representation.NormalizedIntertwining.UnnormalizedBridge

/-!
# Rational presentations of the unnormalized operators in positive rank

The scheme numerator and denominator pull back along the block determinants. A fixed linear
retraction onto the source compact picture extends the polynomial numerator to the chart of all
functions on the maximal compact subgroup.
-/

noncomputable section

open MeasureTheory MeasureTheory.Measure Topology
open scoped NNReal ENNReal CategoryTheory.MonObj
open CategoryTheory AlgebraicGeometry

namespace Langlands.NormalizedIntertwining.Unnormalized

open GeneralLinear Aubert.General
open Plancherel Plancherel.StandardIntertwining Plancherel.UnramifiedOperatorFamily
open GroupScheme AlgebraicGeometry.PointTopology

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local notation "T" => F.canonicalTopologicalData
local instance fieldTopology : TopologicalSpace F.Carrier := (T).topology
local instance fieldValuativeRel : ValuativeRel F.Carrier := (T).valuativeRel
local instance fieldLocal : IsNonarchimedeanLocalField F.Carrier := (T).localField
local instance fieldTopologicalRing : IsTopologicalRing F.Carrier := isTopologicalRing T
local instance fieldT2 : T2Space F.Carrier := (T).fieldT2
local instance glLocallyCompact (n : ℕ) : LocallyCompactSpace (GeneralLinear n F.Carrier) :=
  (T).generalLinearLocallyCompactSpace n
local instance glNonarchimedean (n : ℕ) : NonarchimedeanGroup (GeneralLinear n F.Carrier) :=
  (T).generalLinearNonarchimedean n

variable {m : ℕ} (B : BlockShape (m + 1)) (σ : Equiv.Perm (Fin B.length))
  (π : Blocks.{uF, uV} F.canonicalTopologicalData B)

local instance leviAffineHom : IsAffineHom (leviScheme F B).X.hom :=
  (leviScheme_isConnectedReductive F B).isAffineHom
local instance leviAffine : IsAffine (leviScheme F B).X.left :=
  isAffine_of_isAffineHom (leviScheme F B).X.hom
local instance leviLocallyOfFiniteType : LocallyOfFiniteType (leviScheme F B).X.hom := by
  have := (leviScheme_isConnectedReductive F B).smooth
  infer_instance
local instance leviPointTopology : TopologicalSpace (rationalPoints (leviScheme F B)) :=
  rationalPointTopology F.Carrier (leviScheme F B).X

local notation "A" => embeddedInducing T B π 0
local notation "K" => compactOpen F (m + 1)
local notation "C₀" => CompactInductionPicture B.generalSemidirectDecomposition K A
local notation "C₁" => CompactInductionPicture (targetDecomposition F B σ) K A

/-- Inclusion of the fixed compact picture into the chart of all functions on `K`. -/
def sourceChartInclusion :
    CompactInductionPicture B.generalSemidirectDecomposition (compactOpen F (m + 1))
      (embeddedInducing F.canonicalTopologicalData B π 0) →ₗ[ℂ]
        CompactChart F.canonicalTopologicalData B π where
  toFun f k := f.1.1 k
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- The source chart inclusion has a fixed linear retraction. -/
theorem exists_sourceChartRetraction :
    ∃ L : CompactChart T B π →ₗ[ℂ] C₀, ∀ f, L (sourceChartInclusion F B π f) = f := by
  have hinj : Function.Injective (sourceChartInclusion F B π) := by
    intro f g h
    apply Subtype.ext
    apply Subtype.ext
    exact h
  obtain ⟨L, hL⟩ := LinearMap.exists_leftInverse_of_injective (sourceChartInclusion F B π)
    (LinearMap.ker_eq_bot.mpr hinj)
  exact ⟨L, fun f => LinearMap.congr_fun hL f⟩

/-- Weyl left translation and tensor reindexing on the fixed target compact picture. -/
def targetChartMap : C₁ →ₗ[ℂ] CompactChart T (permutedShape B σ) (permutedBlocks σ π) := by
  change C₁ →ₗ[ℂ] (K → BlockTensor T (permutedShape B σ) (permutedBlocks σ π))
  let w : K := ⟨weylRepresentative B σ, weylRepresentative_mem_compactOpen F B σ⟩
  let reindex := PiTensorProduct.reindex ℂ (fun i => (π i : Type uV)) σ
  exact {
    toFun f k := reindex (f.1.1 (w⁻¹ * k))
    map_add' f g := funext fun k =>
      map_add reindex (f.1.1 (w⁻¹ * k)) (g.1.1 (w⁻¹ * k))
    map_smul' c f := funext fun k =>
      map_smul reindex c (f.1.1 (w⁻¹ * k)) }

set_option maxHeartbeats 1000000 in
theorem sourceChartInclusion_restriction (s : Fin B.length → ℂ) (f : induced T B π s) :
    sourceChartInclusion F B π (schemeSourceRestriction F B A
      (schemeParameterMap F B (parameterPoint T s)) (schemeSourceBridge F B π s f)) =
      compactRestriction («T» := T) (B := B) (π := π) (s := s) f :=
  rfl

set_option maxHeartbeats 1000000 in
theorem targetChartMap_restriction (s : Fin B.length → ℂ)
    (J : (DynamicNormalization.leviTwistedInductionFunctor (targetDecomposition F B σ)
      (isClosed_targetRadical F B σ)).obj
        (schemeInducing F B A (schemeParameterMap F B (parameterPoint T s)))) :
    targetChartMap F B σ π (schemeTargetRestriction F B σ A
      (schemeParameterMap F B (parameterPoint T s)) J) =
      compactRestriction («T» := T) (B := permutedShape B σ) (π := permutedBlocks σ π)
        (s := permutedParameter σ s) (schemeTargetBridge F B σ π s J) := by
  funext k
  exact (schemeTargetBridge_eval F B σ π s J k).symm

theorem schemeParameterMap_mem_decayRegion {E : ℕ} {s : Fin B.length → ℂ}
    (hs : parameterMap F B (parameterPoint T s) ∈ decayRegion F B σ E) :
    schemeParameterMap F B (parameterPoint T s) ∈ schemeDecayRegion F B σ E := by
  change schemeCharacterEquiv F B (schemeParameterMap F B (parameterPoint T s)) ∈
    decayRegion F B σ E
  rw [schemeCharacterEquiv_schemeParameterMap]
  exact hs

local instance targetMeasurable : MeasurableSpace (targetRadical F B σ) := borel _
local instance targetBorel : BorelSpace (targetRadical F B σ) := ⟨rfl⟩
local instance intersectionMeasurable :
    MeasurableSpace ((B.unipotentSubgroup F.Carrier).subgroupOf (targetRadical F B σ)) := borel _
local instance intersectionBorel :
    BorelSpace ((B.unipotentSubgroup F.Carrier).subgroupOf (targetRadical F B σ)) := ⟨rfl⟩
local instance quotientMeasurable :
    MeasurableSpace (QuotientSpace (U := B.unipotentSubgroup F.Carrier) (targetRadical F B σ)) :=
  borel _
local instance quotientBorel :
    BorelSpace (QuotientSpace (U := B.unipotentSubgroup F.Carrier) (targetRadical F B σ)) := ⟨rfl⟩

set_option maxHeartbeats 2000000 in
/-- The unnormalized integral for any additive Haar measure has a rational presentation
for positive ambient rank. -/
theorem exists_unnormalizedPresentation_positive [MeasurableSpace F.Carrier] [BorelSpace F.Carrier]
    (μF : MeasureTheory.Measure F.Carrier) [μF.IsAddHaarMeasure]
    (hπ : ∀ i, Representation.IsIrreducible (π i).representation ∧ (π i).IsAdmissible) :
    ∃ P : RationalFamily («T» := T) (B := B) (B' := permutedShape B σ) («ι» := Fin B.length)
      π (permutedBlocks («T» := T) (B := B) σ π) id (permutedParameter σ),
      IsUnnormalizedPresentation («T» := T) (B := B) μF σ π P := by
  obtain ⟨μU', μI, hUhaar, hUreg, hUinv, hIhaar, hIreg, hIinv, hqν⟩ :=
    exists_isCompatible_inversionMeasure F B σ μF
  have : IsHaarMeasure μU' := hUhaar
  have : μU'.Regular := hUreg
  have : IsMulRightInvariant μU' := hUinv
  have : IsHaarMeasure μI := hIhaar
  have : μI.Regular := hIreg
  have : IsMulRightInvariant μI := hIinv
  have hadm : (A).IsAdmissible := embeddedInducing_zero_isAdmissible hπ
  have hfin : (A).HasFiniteLength := embeddedInducing_zero_hasFiniteLength hπ
  obtain ⟨D, hcoeff⟩ := exists_coefficientGrowth F B A hadm hfin
  let p := schemeContinuationData F B σ μF μU' μI hqν A hadm hfin D hcoeff
  obtain ⟨L, hL⟩ := exists_sourceChartRetraction F B π
  let den := regularPullback (schemeNorms F B) (parameterNorms T (Fin B.length))
    (schemeBlockDeterminants F B) (schemeBlockDeterminants_mem_commonNormKernel F B) p.denominator
  let χs := fun s : Fin B.length → ℂ => schemeParameterMap F B (parameterPoint T s)
  have hden : ∃ s, regularEval T den s ≠ 0 := by
    obtain ⟨s, hs⟩ := exists_parameterMap_mem_decayRegion F B σ ((m + 1) * D)
    exact ⟨s, p.denominator_nonzero ⟨χs s, schemeParameterMap_mem_decayRegion F B σ hs⟩⟩
  let Q : ParameterCharacter T (Fin B.length) → CompactChart T B π →ₗ[ℂ]
      CompactChart T (permutedShape B σ) (permutedBlocks σ π) := fun χ =>
    (targetChartMap F B σ π).comp ((p.numerator (schemeParameterMap F B χ)).comp L)
  have hQ : IsPolynomialOperatorOn Set.univ (fun χ => Q χ.val) :=
    IsPolynomialOperatorOn.pullback (fun χ _ => Set.mem_univ _)
      ((p.polynomial.precomp L).postcomp (targetChartMap F B σ π))
  let num := fun s : Fin B.length → ℂ => alignSchemeIntertwiner F B σ π s
    (schemeNumerator F B σ μF μU' μI hqν A hadm hfin D hcoeff (χs s))
  have hchart (s : Fin B.length → ℂ) (f : induced T B π s) :
      compactRestriction (num s f) = Q (parameterPoint T s) (compactRestriction f) := by
    let f₀ := schemeSourceBridge F B π s f
    let J := schemeNumerator F B σ μF μU' μI hqν A hadm hfin D hcoeff (χs s)
    let S := schemeSourceRestriction F B A (χs s)
    have hsource : L (compactRestriction f) = S f₀ :=
      (congrArg L (sourceChartInclusion_restriction F B π s f)).symm.trans (hL (S f₀))
    calc
      compactRestriction (num s f) =
          targetChartMap F B σ π (schemeTargetRestriction F B σ A (χs s) (J f₀)) :=
        (targetChartMap_restriction F B σ π s (J f₀)).symm
      _ = targetChartMap F B σ π (p.numerator (χs s) (S f₀)) :=
        congrArg (targetChartMap F B σ π)
          (schemeNumerator_restriction F B σ μF μU' μI hqν A hadm hfin D hcoeff (χs s) f₀).symm
      _ = Q (parameterPoint T s) (compactRestriction f) :=
        congrArg (fun x => targetChartMap F B σ π (p.numerator (χs s) x)) hsource.symm
  let P : RationalFamily («T» := T) (B := B) (B' := permutedShape B σ) («ι» := Fin B.length)
      π (permutedBlocks («T» := T) (B := B) σ π) id (permutedParameter σ) :=
    ⟨den, hden, Q, hQ, num, hchart⟩
  obtain ⟨c, hc⟩ := exists_forall_mem_decayRegion F B σ ((m + 1) * D)
  refine ⟨P, c, fun s hs => ?_⟩
  let χ : schemeDecayRegion F B σ ((m + 1) * D) :=
    ⟨χs s, schemeParameterMap_mem_decayRegion F B σ (hc s hs)⟩
  have hb : P.IsRegularAt s := p.denominator_nonzero χ
  refine ⟨hb, ?_⟩
  let transport := alignSchemeIntertwiner F B σ π s
  let J := schemeIntertwiner F B σ μF μU' μI hqν A hadm D hcoeff χ
  have hnum : num s = p.denominator.val χ.val • transport J :=
    (congrArg transport
      (schemeNumerator_eq_smul F B σ μF μU' μI hqν A hadm hfin D hcoeff χ)).trans
      (map_smul transport _ J)
  have hvalue : P.value s = transport J := by
    change (p.denominator.val χ.val)⁻¹ • num s = transport J
    rw [hnum, smul_smul, inv_mul_cancel₀ (p.denominator_nonzero χ), one_smul]
  rw [hvalue]
  apply isIntertwiningIntegral_alignSchemeIntertwiner F B σ π s μF J
  intro f
  exact fullSourceIntertwiner_spec B.generalSemidirectDecomposition
    (B.isClosed_unipotentSubgroup F.Carrier) (targetDecomposition F B σ)
    (isClosed_targetRadical F B σ) _
    (inversionMeasure T B μF σ) μU' μI hqν (B.isClosed_leviSubgroup F.Carrier)
    (squaredModulusCompatibility F B σ)
    (domain_twist_eq_top F B σ μF μU' μI hqν A hadm D hcoeff
      (χ := schemeCharacterEquiv F B χ.val) χ.2) f

end Langlands.NormalizedIntertwining.Unnormalized
