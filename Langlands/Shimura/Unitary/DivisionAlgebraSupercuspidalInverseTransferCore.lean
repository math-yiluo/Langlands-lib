import Langlands.Shimura.Unitary.DivisionAlgebraSupercuspidalLocalData
import Langlands.Shimura.Unitary.DivisionAlgebraSupercuspidalInverseTransferStatement
import Langlands.TraceFormula.SupercuspidalInverseTransferSummand
import Langlands.TraceFormula.DivisionAlgebraCuspidalRangeNormalizedTraceComparisonStatement
import Langlands.TraceFormula.TwoPlaceAssembly
import Langlands.Representation.CuspidalSupport.CuspidalTensorAssociationProof

/-! # Transfer to `GL_{r+1}` of the supercuspidal division class, from the comparison

`divisionAlgebraSupercuspidalInverseTransfer_of_inputs` proves
`DivisionAlgebraSupercuspidalInverseTransferStatement` from the normalized range comparison, the
spectral expansion of the cuspidal `L²([GL_n])`, the exact restricted trace factorization,
`DivisionOutsideComponentsPlaceLevelStatement`, the local genericity of cuspidal summands, the
archimedean statements, the supercuspidal coefficient trace relation and the local
correspondence. The proof sets up the comparison, the spectral expansions and the factorization
data as in `divisionAlgebraSupercuspidalUniqueness_of_inputs` and applies
`exists_globalTransfer_of_isSupercuspidalDivisionSummand`. See the paired Markdown. -/

noncomputable section

set_option autoImplicit false

open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct
open Langlands.Automorphic Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Global.RestrictionSplitCentre Langlands.GroupScheme
open Langlands.Shimura.FiniteUnitary Langlands.TraceFormula Langlands.JacquetLanglands
open Langlands.HarmonicAnalysis (SchwartzBruhat)

namespace Langlands.Shimura.HarrisClozel

local instance inverseCoreIsAffine (F : Type) [Field F] (n : ℕ) :
    IsAffine (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin n) (CommRingCat.of F)

local instance inverseCoreSmooth (F : Type) [Field F] (n : ℕ) :
    Smooth (GroupScheme.GeneralLinear.groupScheme (Fin n) (CommRingCat.of F)).X.hom :=
  GroupScheme.GeneralLinear.smoothStatement (Fin n) (CommRingCat.of F)

/-- The Borel σ-algebra on `GL_n(F_p)` at a finite place `p`. -/
local instance inverseCoreMeasurable (F : Type) [Field F] [NumberField F]
    (n : ℕ) (p : Langlands.Global.FinitePlace F) :
    MeasurableSpace (GeneralLinear n (FiniteCompletion F p)) :=
  borel _

local instance inverseCoreBorel (F : Type) [Field F] [NumberField F] (n : ℕ)
    (p : Langlands.Global.FinitePlace F) :
    BorelSpace (GeneralLinear n (FiniteCompletion F p)) :=
  ⟨rfl⟩

/-- The Borel σ-algebra on `GL_n(F ⊗ ℝ)`. -/
local instance inverseCoreInfiniteMeasurable (F : Type) [Field F] [NumberField F] (n : ℕ) :
    MeasurableSpace (InfiniteAdelicGL F n) :=
  borel _

local instance inverseCoreInfiniteBorel (F : Type) [Field F] [NumberField F] (n : ℕ) :
    BorelSpace (InfiniteAdelicGL F n) :=
  ⟨rfl⟩

set_option backward.isDefEq.respectTransparency false

set_option maxHeartbeats 64000000 in
set_option synthInstance.maxHeartbeats 400000 in
/-- **Transfer to `GL_{r+1}` of the supercuspidal division class, from the comparison.**
`DivisionAlgebraSupercuspidalInverseTransferStatement` follows from the normalized range
comparison, the spectral expansion of the cuspidal `L²([GL_n])`, the exact restricted trace
factorization, `DivisionOutsideComponentsPlaceLevelStatement`, the local genericity of cuspidal
summands, the archimedean statements, the supercuspidal coefficient trace relation and the local
correspondence. -/
theorem divisionAlgebraSupercuspidalInverseTransfer_of_inputs
    (hGT : DivisionAlgebraCuspidalRangeNormalizedTraceComparisonStatement)
    (hsplit : GeneralLinearCuspidalTestSpectralExpansionStatement)
    (hfact : GroupSchemeL2ExactRestrictedTraceFactorizationStatement)
    (hL : DivisionHeckeClass.DivisionOutsideComponentsPlaceLevelStatement)
    (hgen : GeneralLinearCanonicalCuspidalLocalGenericityStatement)
    (harch : ArchimedeanUnitaryCharacterSeparationStatement.{0, 0, 0, 0})
    (htc : ArchimedeanUnitaryTraceClassStatement.{0, 0})
    (hNM : SupercuspidalCoefficientDivisionMatchingTraceStatement.{0, 0, 0})
    (hJL : JacquetLanglandsCharZeroStatement.{0, 0, 0}) :
    DivisionAlgebraSupercuspidalInverseTransferStatement := by
  intro F A _ _ _ _ _ r hcen hunit hAn v w hdat hCST hD T hT hTsc
  obtain ⟨hvw, hv, hw, hsplitAt, hsInf⟩ := hdat
  classical
  have := hcen
  -- the global algebra and groups
  have hnt : (0 : A) ≠ 1 := by
    have : Nontrivial A := Module.nontrivial_of_finrank_pos (R := F) (by rw [hAn]; positivity)
    exact zero_ne_one
  have hsimple : Fact (IsSimpleRing A) := ⟨
    letI : Nontrivial A := ⟨⟨0, 1, hnt⟩⟩
    letI : DivisionRing A := DivisionRing.ofIsUnitOrEqZero fun x =>
      (em (x = 0)).elim Or.inr fun hx => Or.inl (hunit x hx)
    inferInstance⟩
  have hG : IsConnectedReductive
      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)) :=
    GroupScheme.GeneralLinear.isConnectedReductiveStatement F (Fin (r + 1))
  have hX : CompactSpace (RestrictionSplitCentre.CanonicalQuotient F
      (FiniteAlgebraUnits.groupScheme (Module.finBasis F A))) :=
    letI : Nontrivial A := ⟨⟨0, 1, hnt⟩⟩
    (Langlands.Global.divisionAlgebraUnitsCompactQuotient F A hunit hD).2.1
  -- the local division algebras at `v` and `w`
  let Δ₁ := FiniteCompletion F v ⊗[F] A
  let : TopologicalSpace Δ₁ := moduleTopology (FiniteCompletion F v) Δ₁
  have : IsModuleTopology (FiniteCompletion F v) Δ₁ := ⟨rfl⟩
  have : FiniteDimensional (FiniteCompletion F v) Δ₁ :=
    inferInstanceAs (FiniteDimensional (FiniteCompletion F v) (FiniteCompletion F v ⊗[F] A))
  have : Algebra.IsCentral (FiniteCompletion F v) Δ₁ :=
    letI := hsimple.out
    Langlands.CentralSimple.isCentral_baseChange F A (FiniteCompletion F v)
  have hΔ₁ : Module.finrank (FiniteCompletion F v) Δ₁ = (r + 1) ^ 2 :=
    Module.finrank_baseChange.trans hAn
  have : Nontrivial Δ₁ :=
    Module.nontrivial_of_finrank_pos (R := FiniteCompletion F v) (by rw [hΔ₁]; positivity)
  let : DivisionRing Δ₁ := DivisionRing.ofIsUnitOrEqZero fun x =>
    (em (x = 0)).elim Or.inr fun hx => Or.inl (hv x hx)
  have : IsTopologicalRing Δ₁ := IsModuleTopology.isTopologicalRing (FiniteCompletion F v) Δ₁
  let Δ₂ := FiniteCompletion F w ⊗[F] A
  let : TopologicalSpace Δ₂ := moduleTopology (FiniteCompletion F w) Δ₂
  have : IsModuleTopology (FiniteCompletion F w) Δ₂ := ⟨rfl⟩
  have : FiniteDimensional (FiniteCompletion F w) Δ₂ :=
    inferInstanceAs (FiniteDimensional (FiniteCompletion F w) (FiniteCompletion F w ⊗[F] A))
  have : Algebra.IsCentral (FiniteCompletion F w) Δ₂ :=
    letI := hsimple.out
    Langlands.CentralSimple.isCentral_baseChange F A (FiniteCompletion F w)
  have hΔ₂ : Module.finrank (FiniteCompletion F w) Δ₂ = (r + 1) ^ 2 :=
    Module.finrank_baseChange.trans hAn
  have : Nontrivial Δ₂ :=
    Module.nontrivial_of_finrank_pos (R := FiniteCompletion F w) (by rw [hΔ₂]; positivity)
  let : DivisionRing Δ₂ := DivisionRing.ofIsUnitOrEqZero fun x =>
    (em (x = 0)).elim Or.inr fun hx => Or.inl (hw x hx)
  have : IsTopologicalRing Δ₂ := IsModuleTopology.isTopologicalRing (FiniteCompletion F w) Δ₂
  let : MeasurableSpace Δ₁ˣ := borel _
  have : BorelSpace Δ₁ˣ := ⟨rfl⟩
  let : MeasurableSpace Δ₂ˣ := borel _
  have : BorelSpace Δ₂ˣ := ⟨rfl⟩
  let t₁ : FiniteCompletion F v ⊗[F] A ≃ₐ[FiniteCompletion F v] Δ₁ := AlgEquiv.refl
  let t₂ : FiniteCompletion F w ⊗[F] A ≃ₐ[FiniteCompletion F w] Δ₂ := AlgEquiv.refl
  -- the Haar measures at `v` and `w`
  obtain ⟨-, hlc₁, -⟩ := divisionPlace_topology_of_division F A v Δ₁ t₁
  obtain ⟨-, hlc₂, -⟩ := divisionPlace_topology_of_division F A w Δ₂ t₂
  let ν₁ : Measure (PlaceGroupPoints F (FiniteAlgebraUnits.groupScheme (Module.finBasis F A))
    (.inr v)) := Measure.haar
  let ν₂ : Measure (PlaceGroupPoints F (FiniteAlgebraUnits.groupScheme (Module.finBasis F A))
    (.inr w)) := Measure.haar
  let μ₁ := (splitLocalHaar F (r + 1) v).map (splitLocalChart F (r + 1) v)
  let μ₂ := (splitLocalHaar F (r + 1) w).map (splitLocalChart F (r + 1) w)
  let μ'₁ := ν₁.map (finiteAlgebraLocalChartContinuousEquiv F A v t₁)
  let μ'₂ := ν₂.map (finiteAlgebraLocalChartContinuousEquiv F A w t₂)
  have hμ₁H : μ₁.IsHaarMeasure := (splitLocalChart F (r + 1) v).isHaarMeasure_map _
  have hμ₂H : μ₂.IsHaarMeasure := (splitLocalChart F (r + 1) w).isHaarMeasure_map _
  have hμ'₁H : μ'₁.IsHaarMeasure :=
    (finiteAlgebraLocalChartContinuousEquiv F A v t₁).isHaarMeasure_map _
  have hμ'₂H : μ'₂.IsHaarMeasure :=
    (finiteAlgebraLocalChartContinuousEquiv F A w t₂).isHaarMeasure_map _
  -- the normalized range comparison
  have hcmp := rangeNormalizedTraceComparison_unfold hGT F A (r + 1) hAn parabolicDynamic hD hG v w
    hvw Δ₁ t₁ Δ₂ t₂ μ₁ μ'₁ μ₂ μ'₂
    (fun p h₁ h₂ => hsplitAt p h₁ h₂) hsInf
  obtain ⟨s, sInf, U', c, hc, hunif, hev, hU', hU's, hbox, hGT'⟩ := hcmp
  -- the topology of the local groups
  have htopD := divisionPlace_topology F A (r + 1) Δ₁ t₁ Δ₂ t₂ s
  have : ∀ p : Langlands.Global.FinitePlace F, TotallyDisconnectedSpace
      (PlaceGroupPoints F (FiniteAlgebraUnits.groupScheme (Module.finBasis F A)) (.inr p)) :=
    fun p => (htopD p).2.2
  have : ∀ p : Langlands.Global.FinitePlace F, TotallyDisconnectedSpace (PlaceGroupPoints F
      (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F)) (.inr p)) :=
    fun p => (splitPlace_topology F (r + 1) p).2.2
  -- the spectral expansions
  obtain ⟨J, P₂, hP₂c, hirr₂, hcusp₂, hexp₂, hsmo⟩ :=
    generalLinearCuspidalTestSpectralExpansion_unfold hsplit hG
  obtain ⟨I, P₁, hP₁c, hirr₁, hsum₁, hexp₁⟩ := compactQuotientSummandExpansion_unfold hD hX
  have hinv₁ : ∀ i g x, x ∈ P₁ i → canonicalL2RightAction F
      (FiniteAlgebraUnits.groupScheme (Module.finBasis F A)) centralSplitTorusCharacter hD g x ∈
        P₁ i := fun i g x hx => (hirr₁ i).2.2.1 g x hx
  -- the Haar measures of the factorizations
  have : ν₁.IsHaarMeasure := by
    have := hlc₁
    infer_instance
  have : ν₂.IsHaarMeasure := by
    have := hlc₂
    infer_instance
  have hdlH : ∀ p, (divisionLocalHaar F A U' hU' v w ν₁ ν₂ p).IsHaarMeasure :=
    isHaarMeasure_divisionLocalHaar U' hU' ν₁ ν₂ hvw
  let μinf₂ : Measure (InfiniteAdelicGroupPoints F
    (GroupScheme.GeneralLinear.groupScheme (Fin (r + 1)) (CommRingCat.of F))) := Measure.haar
  let μinf₁ := μinf₂.map ((GeneralLinearGroupPoints.infiniteHomeomorph F (r + 1)).trans
    (divisionInfiniteChart F A (r + 1) sInf).symm)
  have hμinf₁H : μinf₁.IsHaarMeasure :=
    ((GeneralLinearGroupPoints.infiniteHomeomorph F (r + 1)).trans
      (divisionInfiniteChart F A (r + 1) sInf).symm).isHaarMeasure_map _
  have hμinf₂H : μinf₂.IsHaarMeasure := inferInstance
  -- the factorization data of the summands
  have hvol₁ : ∀ᶠ p in Filter.cofinite, divisionLocalHaar F A U' hU' v w ν₁ ν₂ p
      (divisionCompSubgroup F A U' hU' p : Set (PlaceGroupPoints F
        (FiniteAlgebraUnits.groupScheme (Module.finBasis F A)) (.inr p))) = 1 := by
    refine Filter.eventually_cofinite.mpr
      ((({v, w} : Finset (Langlands.Global.FinitePlace F)) : Set _).toFinite.subset
        fun p hp => ?_)
    by_contra h
    simp only [Finset.coe_insert, Finset.coe_singleton, Set.mem_insert_iff,
      Set.mem_singleton_iff, not_or] at h
    exact hp (divisionLocalHaar_comp_of_ne U' hU' ν₁ ν₂ h.1 h.2)
  have hfac₁ := fun i => nonempty_summandFactorization (hG := hD)
    (U := divisionCompSubgroup F A U' hU') (hU := fun p => (hU' p).2)
    (μp := divisionLocalHaar F A U' hU' v w ν₁ ν₂) (μinf := μinf₁) hfact hunif hev hvol₁ (P₁ i)
    (hirr₁ i)
  have hfac₂ := fun j => nonempty_summandFactorization (hG := hG)
    (U := splitIntegralSubgroup F (r + 1)) (hU := isCompact_splitIntegralSubgroup F (r + 1))
    (μp := splitLocalHaar F (r + 1)) (μinf := μinf₂) hfact
    (isUniformlyIntegral_splitIntegralSubgroup F (r + 1))
    (eventually_mem_splitIntegralSubgroup F (r + 1))
    (Filter.Eventually.of_forall fun p => splitLocalHaar_integral F (r + 1) p) (P₂ j) (hirr₂ j)
  let D₁ := fun i => Classical.choice (hfac₁ i)
  let D₂ := fun j => Classical.choice (hfac₂ j)
  -- the definitions of the measures
  have hμ₁e : μ₁ = (splitLocalHaar F (r + 1) v).map (splitLocalChart F (r + 1) v) := rfl
  have hμ₂e : μ₂ = (splitLocalHaar F (r + 1) w).map (splitLocalChart F (r + 1) w) := rfl
  have hμ'₁e : μ'₁ = ν₁.map (finiteAlgebraLocalChartContinuousEquiv F A v t₁) := rfl
  have hμ'₂e : μ'₂ = ν₂.map (finiteAlgebraLocalChartContinuousEquiv F A w t₂) := rfl
  have hμinfe : μinf₁ = μinf₂.map ((GeneralLinearGroupPoints.infiniteHomeomorph F (r + 1)).trans
      (divisionInfiniteChart F A (r + 1) sInf).symm) := rfl
  refine exists_globalTransfer_of_isSupercuspidalDivisionSummand (hU's := hU's) hNM hJL hgen
    harch htc parabolicDynamic hvw Δ₁ t₁ Δ₂ t₂ μ₁ ?_ μ₂ ?_ μ'₁ ?_ μ'₂ ?_ sInf c hc ?_ ?_ P₂ ?_ P₁
    ?_ μinf₂ μinf₁ ?_ D₁ D₂ r rfl hΔ₂ hirr₂ hcusp₂ ?_ hL hcen hAn hunit hv hw hirr₁ hsum₁ hCST T
    ?_ ?_
  · exact hμ₁e
  · exact hμ₂e
  · exact hμ'₁e
  · exact hμ'₂e
  · exact hbox
  · refine hGT'
  · apply hexp₂
  · first | exact hexp₁
  · exact hμinfe
  · exacts [hsmo]
  · exact hT
  · exact hTsc

end Langlands.Shimura.HarrisClozel
