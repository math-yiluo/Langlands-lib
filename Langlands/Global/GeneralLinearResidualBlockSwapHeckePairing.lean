import Langlands.Global.GeneralLinearResidualBlockSwapHeckeTranslate
import Langlands.Global.AdelicNormOneHeckePairing
import Langlands.Global.GeneralLinearResidualBlockSwapUnequal

/-! # Two-block detection by adjoint Hecke eigenvectors -/

noncomputable section

open MeasureTheory
open scoped NNReal
open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj TensorProduct ComplexConjugate InnerProductSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option synthInstance.maxHeartbeats 150000

namespace Langlands.Global.GeneralLinearResidual

open GroupScheme GroupScheme.GeneralLinear AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Analysis
open CuspidalPairEisenstein AdelicBlockEisensteinGeometry
open GeneralLinearStandardFamily (family blockIndex isIwasawaCompact_p isIwasawaCompact_p_blockIndex
  relativeBlockParameter)

variable (F : Type) [Field F] [NumberField F] (r t : ℕ)

local notation "N" => (r + t + 2)
local notation "B" => blockShape r t
local notation "𝕜" => CommRingCat.of F
local notation "G" => groupScheme (Fin N) 𝕜
local notation "A" => AdelicGroupPoints F G
local notation "fam" => family F N
local notation "I" => blockIndex F N B

private local instance : IsAffine (G).X.left := isAffine_groupScheme (Fin N) 𝕜
private local instance : IsAffineHom (G).X.hom := isAffineHom_groupScheme (n := Fin N) (R := 𝕜)
private local instance : Smooth (G).X.hom := smoothStatement (Fin N) 𝕜
private local instance : LocallyOfFiniteType (G).X.hom := inferInstance
private local instance : Mono (fam).i.hom.hom.left := (fam).maximalSplit.isSplitSubtorus.mono

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

local notation "K" => standardCompactPoints F N
local notation "Kinf" => Subgroup.comap (ContinuousMonoidHom.toMonoidHom (ofInfinite F G)) K
local notation "std" => MatrixRepresentation.standard (Fin N) 𝕜
local notation "dG" => normOneRationalQuotientHaarMeasure F G
local notation "S" => smoothHeightProfiles
open Langlands.Automorphic
open Langlands.Automorphic.DiscreteHeckeIsolation (blockSwapLineClass spehBlockCharacter)
open Langlands.ClassFieldTheory.Global.RelativeWeilGroup (HasUnitaryCentralCharacter)
open Langlands.Unramified

local notation "hGL" => isConnectedReductive_generalLinear F (Fin N)

/-- For each standard Hecke scalar, a common sum of norm-one translations
acts by the moving scalar on the twisted section and its adjoint acts by the
conjugate of the fixed scalar on the quotient vector. -/
def HasBlockSwapHeckePair (ψ : A → ℂ) (x : Lp ℂ 2 dG)
    (a : ∀ i, Fin (1 * twoBlockRanks r t i) → ℂˣ) (q : ℝ)
    {p : ℕ} [Fact p.Prime] (k : PadicField p) (Λ₀ : Eigenvalues ((r + t + 1) + 1)) : Prop :=
  ∀ j : Fin ((r + t + 1) + 2), ∃ (Idx : Type) (s : Finset Idx) (w : Idx → ℂ)
      (u : Idx → normOneSubgroup F G),
    HasBlockSwapSectionHeckeScalar F r t a q k j s w (fun i => (u i).val) ψ ∧
    ∑ i ∈ s, conj (w i) • normOneL2RightTranslate hGL (u i)⁻¹ x =
      conj (standardHeckeScalar k Λ₀ j) • x

set_option maxHeartbeats 2100000 in
theorem blockSwapProfilePairing_difference_zero [CompactSpace (AdeleQuotient F)]
    [Fintype (relativeWeylGroup (fam).i)]
    {d : ℕ} (hs : SmoothOfRelativeDimension d (G).X.hom) (ψ : A → ℂ)
    (hψ : (fam).IsAutomorphicOn hs Kinf std I ψ)
    (hc : (fam).IsCuspidalAlong I ψ)
    (hsp : IsSplitComponentEquivariant ((fam).p I) ((fam).l I) ψ)
    (a : ∀ i, Fin (1 * twoBlockRanks r t i) → ℂˣ) (q : ℝ)
    {p : ℕ} [Fact p.Prime] (k : PadicField p) (Λ₀ : Eigenvalues ((r + t + 1) + 1))
    (x : Lp ℂ 2 dG) (hpair : HasBlockSwapHeckePair F r t ψ x a q k Λ₀)
    (j : Fin ((r + t + 1) + 2)) (f : S) :
    blockSwapProfilePairing F r t ψ x (twoBlockProfileDifference r t a q k Λ₀ j f) = 0 := by
  obtain ⟨Idx, s, w, u, hsec, hx⟩ := hpair j
  obtain ⟨U, _, hU, _⟩ := exists_blockSwapPacketL2 F r t hs ψ hψ hc hsp
  have hdiff := blockSwapProfilePeriodization_difference F r t a q k j s w
    (fun i => (u i).val) hs ψ hψ hsec Λ₀ f
  have he := normOneL2RightTranslate_difference_eq hGL s w u (standardHeckeScalar k Λ₀ j) (U f)
    (U (twoBlockProfileDifference r t a q k Λ₀ j f))
    (blockSwapProfilePeriodization_invariant F r t hs ψ hψ f) (hU f)
    ((hU _).trans (Filter.Eventually.of_forall fun y => hdiff y.out.val))
  rw [blockSwapProfilePairing_eq_inner F r t hU x, he]
  exact inner_normOneL2RightTranslate_difference hGL s w u _ x (U f) hx

set_option maxHeartbeats 1700000 in
/-- Detection of the Speh pair from compatible Hecke actions and a nonzero
pairing, assuming the swap continuation hypotheses for equal ranks. -/
theorem equal_ranks_and_speh_of_blockSwapHeckePair [CompactSpace (AdeleQuotient F)]
    [Fintype (relativeWeylGroup (fam).i)]
    {T : CuspidalOperatorRealization F r} {T' : CuspidalOperatorRealization F t}
    (hT : HasUnitaryCentralCharacter T) (hT' : HasUnitaryCentralCharacter T')
    {φ : AdelicGL F N → ℂ} (hφ : IsSection T T' φ)
    {d : ℕ} (hs : SmoothOfRelativeDimension d (G).X.hom)
    (hcφ : (fam).IsCuspidalAlong I (blockSwapSchemeSection F r t φ))
    (hsφ : IsSplitComponentEquivariant ((fam).p I) ((fam).l I) (blockSwapSchemeSection F r t φ))
    (hp : r = t → ∃ s : ℝ, HasBlockSwapIntertwiningLinePoleProfile F r t φ s (IsBlockSwapSelfPair T T'))
    (hcont : r = t → ∀ g : A, HasRightQuotientContinuation (fun z => blockSwapStandardIntegral F r t
      (blockSwapSchemeSection F r t φ) (z • lineParameter F r t) g))
    (a : ∀ i, Fin (1 * twoBlockRanks r t i) → ℂˣ) {q : ℝ} (hq : 1 < q)
    {p : ℕ} [Fact p.Prime] (k : PadicField p) (Λ₀ : Eigenvalues ((r + t + 1) + 1))
    (x : Lp ℂ 2 dG)
    (hpair : HasBlockSwapHeckePair F r t (blockSwapSchemeSection F r t φ) x a q k Λ₀)
    {f : S} (hne : blockSwapProfilePairing F r t (blockSwapSchemeSection F r t φ) x f ≠ 0) :
    r = t ∧ Finset.univ.val.map (blockSwapLineClass T T' 1) =
      Finset.univ.val.map (fun j : Fin 2 =>
        (⟨r, (T.heckeDeterminantTwist (spehBlockCharacter F 2 j)).isoClass⟩ :
          PositiveRankCuspidalClass F)) ∧
      twoBlockLineEigenvalues r t a q 1 = Λ₀ ∧
      ∃ α : ℂ, ∀ u : S, blockSwapProfilePairing F r t (blockSwapSchemeSection F r t φ) x u =
        α * heightProfileEval 1 u := by
  exact equal_ranks_and_speh_of_blockSwapProfilePairing F r t hT hT' hφ hs hcφ hsφ hp hcont
    a hq k Λ₀ x (blockSwapProfilePairing_difference_zero F r t hs _
      (isAutomorphicOn_blockSwapSchemeSection F r t hφ hs) hcφ hsφ a q k Λ₀ x hpair) hne

end Langlands.Global.GeneralLinearResidual
