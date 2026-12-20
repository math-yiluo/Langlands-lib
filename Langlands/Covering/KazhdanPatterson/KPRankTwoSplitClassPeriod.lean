import Langlands.Covering.KazhdanPatterson.KPRankTwoSplitDiagonalMeasures

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory MeasureTheory.Measure Set Filter
open scoped CategoryTheory.MonObj NNReal Classical CompactlySupported
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 350000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.TraceFormula Langlands.QuotientIntegration Langlands.BaseChange
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Global.GeneralLinearStandardFamily Langlands.Global.GeneralLinearGroupPoints
  Langlands.Global.ArthurParabolicSpaces Langlands.Global.ArthurTruncation
  Langlands.Global.AdelicSiegelFactors Langlands.GroupScheme.RealTorusSpace
  Langlands.Global.RestrictionSplitCentre JacquetLanglands
open Langlands.GroupScheme.GeneralLinear (diagonalMatrixUnits)
variable (F : Type) [Field F] [NumberField F]
local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F)
private local instance : IsAffine (G).X.left := GroupScheme.GeneralLinear.isAffine_groupScheme (Fin 2) _
private local instance : Smooth (G).X.hom := GroupScheme.GeneralLinear.smoothStatement (Fin 2) _
local notation "H" => AdelicGroupPoints F G
local notation "N" => AdelicGL.determinantNormOne F 2
local notation "Δ" => adelicDeterminantNormOneRational F 2
local notation "Z" => ordinaryDiagonal F
local notation "σ" => kpTraceNormOneEmbedding F 2
local notation "δ₀" => diagonalMatrixUnits (n := Fin 2) F
local notation "P" => RegularSplitPair F
private local instance : T2Space (N) := (normOneAdelicHomeomorph F 2).symm.toHomeomorph.isEmbedding.t2Space
private local instance : DiscreteTopology (Δ) := kpTraceNormOneRational_discrete F 2

/-- The ordinary class period of the diagonal matrix with entries `s`. -/
def splitClassPeriod (ν : Measure (LeftQuotient Δ)) (u : C_c(↥N, ℂ))
    (B : Set (LeftQuotient Δ)) (s : P) : ℂ :=
  ∫ y in B, rationalClassKernel Δ σ u (splitPairClass s) y ∂ν

attribute [local irreducible] family
variable {K : Subgroup (AdelicGroupPoints F (GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F)))}
  (hK : IsIwasawaCompact (Standard.parabolicHom (family F 2).i (family F 2).ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F (family F 2).i (family F 2).ν ∅))
  (hmax : IsMaximalCompactSubgroup F (GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F)) K)
local notation "I" => NumberField.InfinitePlace F
local notation "W" => placeSplitOrbitIntegral F hK hρ hmax
local notation "C" => splitQuotientCutoff F hK hρ

/-- On any sufficiently large set of finite places the sum over joint coordinates is exact.
The same threshold works for all pairs. -/
theorem weightedSplitOrbitIntegral_joint (b : H) (ν : Measure (LeftQuotient Z))
    [IsFiniteMeasureOnCompacts ν] (u : C_c(↥N, ℂ)) :
    ∃ S₀ : Finset (FinitePlace F), ∀ S, S₀ ⊆ S → ∀ s : P,
      weightedSplitOrbitIntegral F hK hρ b ν u s =
        ∑ i : I ⊕ S, W b ν u (kpJointPlaces S i).swap s := by
  obtain ⟨V,hV,he⟩ := finite_placeSplitOrbitIntegral F hK hρ hmax b ν u
  refine ⟨V.toRight,fun S hS s => ?_⟩
  let j := (kpJointPlaces S).trans (Equiv.sumComm _ _).toEmbedding
  have hsub : V ⊆ Finset.univ.map j := by
    rintro (v|v) hv
    · exact Finset.mem_map.mpr ⟨.inl v,Finset.mem_univ _,rfl⟩
    · exact Finset.mem_map.mpr ⟨.inr ⟨v,hS (Finset.mem_toRight.mpr hv)⟩,Finset.mem_univ _,rfl⟩
  rw [he, Finset.sum_subset hsub (fun v _ hv => hV v hv s), Finset.sum_map]
  rfl


variable [MeasurableSpace (AdelicGL.determinantNormOne F 2)]
  [BorelSpace (AdelicGL.determinantNormOne F 2)]
  [LocallyCompactSpace (AdelicGL.determinantNormOne F 2)]
  [SecondCountableTopology (AdelicGL.determinantNormOne F 2)]
/-- The translated cutoff gives an affine function of the truncation parameter
with the constant term expressed on the joint place index set. -/
theorem splitClassPeriod_affine {μN : Measure (N)} [μN.IsHaarMeasure] [μN.IsMulRightInvariant]
    (m : CommonCentralizerMeasures Δ Z μN) {ν : Measure (LeftQuotient Δ)}
    (hν : IsCompatible Δ μN Measure.count ν) (b : H) (u : C_c(↥N, ℂ)) :
    ∃ S₀ : Finset (FinitePlace F), ∀ S, S₀ ⊆ S → ∀ s : P, ∀ᶠ R : ℝ in atTop,
      splitClassPeriod F ν u (C b R) s = (splitDegreeFactor F m.rational : ℂ) *
        (2 * (R : ℂ) * splitOrbitIntegral F m.orbital u s -
          ∑ i : I ⊕ S, W b m.orbital u (kpJointPlaces S i).swap s) := by
  let := m.rightInvariant
  let := m.finiteOnCompacts
  let := m.orbital_compatible.regular
  obtain ⟨S₀,hS₀⟩ := weightedSplitOrbitIntegral_joint F hK hρ hmax b m.orbital u
  refine ⟨S₀,fun S hS s => ?_⟩
  filter_upwards [integral_splitOrbitSeries F hK hρ hν m.orbital_compatible m.rational_compatible b
    s.val s.property u] with R hR
  unfold splitClassPeriod
  rw [splitClassKernel_eq_series, ← hS₀ S hS s]
  exact hR.2

end Langlands.KazhdanPatterson.RankTwoMoments
