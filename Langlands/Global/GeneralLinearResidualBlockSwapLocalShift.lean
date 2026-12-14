import Langlands.Global.GeneralLinearResidualBlockSwapGramShift
import Langlands.Global.GeneralLinearResidualBlockSwapPointGrowth
import Langlands.Global.RankinSelberg.SelfPairContragredient

/-! # The two-block Gram shift from normalized local data -/

noncomputable section

set_option autoImplicit false
open CategoryTheory AlgebraicGeometry NumberField MeasureTheory
open scoped CategoryTheory.MonObj

set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000

namespace Langlands.Global.GeneralLinearResidual

open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions
open CuspidalPairEisenstein AdelicBlockEisensteinGeometry
open GeneralLinearStandardFamily (family blockIndex)

variable (F : Type) [Field F] [NumberField F] (r t : ℕ)

local notation "N" => (r + t + 2)
local notation "C" => blockSwapTargetShape r t
local notation "𝕜" => CommRingCat.of F
local notation "G" => groupScheme (Fin N) 𝕜
local notation "A" => AdelicGroupPoints F G
local notation "K₀" => standardCompactPoints F N
local notation "Kinf" => Subgroup.comap (ContinuousMonoidHom.toMonoidHom (ofInfinite F G)) K₀
local notation "fam" => family F N
local notation "J" => blockIndex F N C

private local instance : IsAffine (G).X.left := isAffine_groupScheme (Fin N) 𝕜
private local instance : IsAffineHom (G).X.hom := isAffineHom_groupScheme (n := Fin N) (R := 𝕜)
private local instance : Smooth (G).X.hom := smoothStatement (Fin N) 𝕜
private local instance : LocallyOfFiniteType (G).X.hom := inferInstance
private local instance : Mono (fam).i.hom.hom.left := (fam).maximalSplit.isSplitSubtorus.mono
attribute [local instance] StandardParabolicFamily.isClosedImmersion_p
open Langlands.ClassFieldTheory.Global.RelativeWeilGroup (HasUnitaryCentralCharacter)
local notation "std" => MatrixRepresentation.standard (Fin N) 𝕜

open Langlands.Automorphic CuspidalPairPoles Oneplace InfinitePlaceFamily
open Langlands.Archimedean HarmonicAnalysis
open CompletionPadic (padicField)
open CuspidalPairFunctionalEquation (FinitePairFactorChoice HasIrreducibleAdmissibleComponents)

variable {F r t} [CompactSpace (AdeleQuotient F)]
  {T : CuspidalOperatorRealization F r} {T' : CuspidalOperatorRealization F t}
  {Td : CuspidalOperatorRealization F r} {Td₂ : CuspidalOperatorRealization F t}
  {ψ : UnitaryAdditiveCharacter (Adeles F)}
  {P₂ : CuspidalSpectralPresentation.{0, 0} T'}
  {Pd : CuspidalSpectralPresentation.{0, 0} Td} {Pd₂ : CuspidalSpectralPresentation.{0, 0} Td₂}

local notation "Rect" v:max => Matrix (Fin (t + 1)) (Fin (r + 1)) (FiniteCompletion F v)
private local instance (v : FinitePlace F) : MeasurableSpace (FiniteCompletion F v) := borel _

/-- The two inducing blocks have equal size and equivalent operator realizations.
The second block in the inducing section is the dual of `T'`. -/
def IsBlockSwapSelfPair (T : CuspidalOperatorRealization F r)
    (T' : CuspidalOperatorRealization F t) : Prop :=
  ∃ hrt : r = t, Nonempty (OperatorRealization.Equivalence (n := t + 1)
    (hrt ▸ T.realization) (dualRealization T').realization)

theorem isBlockSwapSelfPair_iff : IsBlockSwapSelfPair T T' ↔
    ∃ hrt : r = t, OperatorRealization.IsContragredientOf (n := t + 1)
      (hrt ▸ T.realization) T'.realization := by
  have hd : (dualRealization T').realization.IsContragredientOf T'.realization :=
    (cuspidalContragredientExistence F t T').choose_spec
  constructor
  · rintro ⟨hrt, ⟨e⟩⟩
    exact ⟨hrt, hd.of_equivalence_right e.symm⟩
  · rintro ⟨hrt, h⟩
    exact ⟨hrt, h.nonempty_equivalence hd⟩

private theorem unitary_dual_of_split (hs : IsTrivialOnSplitCentre T') :
    HasUnitaryCentralCharacter (dualRealization T') := by
  have hu := cuspidalSplitCentreUnitaryCentralCharacter F t T' hs
  obtain ⟨ω, hωu, hω⟩ := HasUnitaryCentralCharacter.conjugate hu
  have hd : (dualRealization T').realization.IsContragredientOf T'.realization :=
    (cuspidalContragredientExistence F t T').choose_spec
  obtain ⟨e⟩ := (RankinSelbergGlobal.SelfPair.conjugate_isContragredientOf T' hu).nonempty_equivalence hd
  exact ⟨ω, hωu, e.hasCentralCharacter hω⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 4096 in
/-- The local holomorphy and growth inputs give the two-block Gram shift.
Only equivalent inducing blocks can contribute a residue. -/
theorem exists_blockSwapCompactLeviPairingOnLine_gramShift_of_local
    [Fintype (relativeWeylGroup (fam).i)]
    (D : CuspidalSpectralPresentation.{0, 0} T)
    (Dd : CuspidalSpectralPresentation.{0, 0} (dualRealization T'))
    (hloc : BlockSwapLocalHolomorphyInputs.{0})
    (hsT : IsTrivialOnSplitCentre T) (hsT' : IsTrivialOnSplitCentre T')
    {h : HasIrreducibleAdmissibleComponents D}
    {h₂ : HasIrreducibleAdmissibleComponents P₂}
    {hd : HasIrreducibleAdmissibleComponents Pd}
    {hd₂ : HasIrreducibleAdmissibleComponents Pd₂}
    (e : FinitePairFactorChoice ψ D P₂ Pd Pd₂ h h₂ hd hd₂)
    (S : Finset (FinitePlace F)) (hD : D.exceptional ⊆ S) (hP₂ : P₂.exceptional ⊆ S)
    (hDd : Dd.exceptional ⊆ S)
    (hI : ∀ v, (Dd.localComponent v).IsIrreducible)
    (hA : ∀ v, (Dd.localComponent v).IsAdmissible)
    {φ : AdelicGL F N → ℂ} (hφ : IsSection T T' φ) (hsph : IsSphericalSectionOutside T T' S φ)
    (hspan : HasFiniteSliceSpan D.finiteSlice.subspace Dd.finiteSlice.subspace φ)
    (hπ₁ : ∀ v, (D.localFactor v).IsAdmissible)
    (hπ₁simple : ∀ v, IsSimpleModule (MonoidAlgebra ℂ (FiniteLocalGL F (r + 1) v))
      (SmoothRep.representation (D.localFactor v)).asModule)
    (hπ₂ : ∀ v, (Dd.localFactor v).IsAdmissible)
    (hπ₂simple : ∀ v, IsSimpleModule (MonoidAlgebra ℂ (FiniteLocalGL F (t + 1) v))
      (SmoothRep.representation (Dd.localFactor v)).asModule)
    (μFin : ∀ v : FinitePlace F, Measure (Rect v)) [∀ v, (μFin v).IsAddHaarMeasure]
    (hμFin : ∀ v, HEq (μFin v) (@RankinSelberg.rectangularMeasure _ _
      (padicField v).canonicalTopologicalData.topology
      (@borel _ (padicField v).canonicalTopologicalData.topology) (e.measure v) (t + 1) (r + 1)))
    (μArch : ∀ i : Index F, AdditiveHaarMeasure (placeField i))
    (aR : {v : NumberField.InfinitePlace F // NumberField.InfinitePlace.IsReal v} → ℝˣ)
    (aC : {v : NumberField.InfinitePlace F // NumberField.InfinitePlace.IsComplex v} → ℂˣ)
    (hg : HasStandardBlockSwapArchimedeanGrowth T T' aR aC)
    {d : ℕ} (hs : SmoothOfRelativeDimension d (G).X.hom)
    {test : A → ℂ} (ht : (fam).IsAutomorphicOn hs Kinf std J test)
    (hc : (fam).IsCuspidalAlong J test) :
    ∃ (M : ℂ → ℂ) (σ : ℝ), HasBlockSwapGramShift
      (blockSwapCompactLeviPairingOnLine F r t φ test) M (IsBlockSwapSelfPair T T') σ := by
  obtain ⟨s, hdim⟩ := exists_finiteDimensional_blockSwapIntertwiningLineSpan F r t hφ
  rw [isBlockSwapSelfPair_iff]
  have hp := blockSwapIntertwiningLinePoleProfile_of_local D Dd hloc hsT hsT'
    (unitary_dual_of_split hsT') e S hD hP₂ hDd hI hA hφ hsph hspan hπ₁ hπ₁simple hπ₂ hπ₂simple
    μFin hμFin μArch aR aC (σ := s)
  exact exists_blockSwapCompactLeviPairingOnLine_gramShift F r t
    (cuspidalSplitCentreUnitaryCentralCharacter F r T hsT)
    (cuspidalSplitCentreUnitaryCentralCharacter F t T' hsT') hφ hs ht hc hp
    (blockSwapStandardIntegral_hasRightQuotientContinuation_of_local D Dd hsT hsT'
      e S hD hP₂ hDd hI hA hφ hsph hspan hπ₁ hπ₁simple hπ₂ hπ₂simple μFin hμFin μArch aR aC hg)

end Langlands.Global.GeneralLinearResidual
