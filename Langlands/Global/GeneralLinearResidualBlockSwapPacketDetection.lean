import Langlands.Global.GeneralLinearResidualBlockSwapPacketL2
import Langlands.Global.GeneralLinearResidualBlockSwapSourceShift
import Langlands.Global.GeneralLinearResidualTwoBlockDetection

/-! # Detection by incomplete Eisenstein series for equal blocks -/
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
local notation "P" => StandardParabolicFamily.P (family F N) I

private local instance : IsAffine (G).X.left := isAffine_groupScheme (Fin N) 𝕜
private local instance : IsAffineHom (G).X.hom := isAffineHom_groupScheme (n := Fin N) (R := 𝕜)
private local instance : Smooth (G).X.hom := smoothStatement (Fin N) 𝕜
private local instance : LocallyOfFiniteType (G).X.hom := inferInstance
private local instance : Mono (fam).i.hom.hom.left := (fam).maximalSplit.isSplitSubtorus.mono

attribute [local instance] StandardParabolicFamily.isClosedImmersion_p

local notation "K" => standardCompactPoints F N
local notation "H" => (Fin 1 → ℝ)
local notation "V[" n "]" => EuclideanSpace ℝ (Fin n)
local notation "Kinf" => Subgroup.comap (ContinuousMonoidHom.toMonoidHom (ofInfinite F G)) K
local notation "std" => MatrixRepresentation.standard (Fin N) 𝕜
local notation "dG" => normOneRationalQuotientHaarMeasure F G
local notation "E" => blockSwapLineCoordinates F r t
local notation "hI₀" => isIwasawaCompact_p_blockIndex F N B


local notation "S" => smoothHeightProfiles
local notation "Q₁" => NormOneRationalQuotient F G
open Langlands.Automorphic Langlands.Unramified
open Langlands.Automorphic.DiscreteHeckeIsolation (blockSwapLineClass spehBlockCharacter)
open Langlands.ClassFieldTheory.Global.RelativeWeilGroup (HasUnitaryCentralCharacter)

/-- Pair a vector on the norm-one quotient with the incomplete Eisenstein
series of a smooth compact height profile. -/
def blockSwapProfilePairing (ψ : A → ℂ) (x : Lp ℂ 2 dG) (f : S) : ℂ :=
  ∫ q : Q₁, ⟪x q, blockSwapProfilePeriodization F r t ψ f q.out.val⟫_ℂ ∂dG

set_option maxHeartbeats 900000 in
theorem blockSwapProfilePairing_eq_inner {ψ : A → ℂ} {U : S →ₗ[ℂ] Lp ℂ 2 dG}
    (hU : ∀ f, U f =ᵐ[dG] fun q : Q₁ => blockSwapProfilePeriodization F r t ψ f q.out.val)
    (x : Lp ℂ 2 dG) (f : S) : blockSwapProfilePairing F r t ψ x f = ⟪x, U f⟫_ℂ := by
  rw [blockSwapProfilePairing, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [hU f] with q hq
  exact congrArg (fun z : ℂ => ⟪x q, z⟫_ℂ) hq.symm

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 4096 in
/-- If the profile functional is nonzero and annihilates the Hecke differences,
the shifted diagonal formula forces the two cuspidal classes to be a Speh pair. -/
theorem speh_of_blockSwapProfilePairing [CompactSpace (AdeleQuotient F)]
    [Fintype (relativeWeylGroup (fam).i)] (hrt : r = t)
    {T : CuspidalOperatorRealization F r} {T' : CuspidalOperatorRealization F t}
    (hT : HasUnitaryCentralCharacter T) (hT' : HasUnitaryCentralCharacter T')
    {φ : AdelicGL F N → ℂ} (hφ : IsSection T T' φ)
    {d : ℕ} (hs : SmoothOfRelativeDimension d (G).X.hom)
    (hcφ : (fam).IsCuspidalAlong I (blockSwapSchemeSection F r t φ))
    (hsφ : IsSplitComponentEquivariant ((fam).p I) ((fam).l I) (blockSwapSchemeSection F r t φ))
    {s : ℝ} (hp : HasBlockSwapIntertwiningLinePoleProfile F r t φ s (IsBlockSwapSelfPair T T'))
    (hcont : ∀ g : A, HasRightQuotientContinuation (fun z => blockSwapStandardIntegral F r t
      (blockSwapSchemeSection F r t φ) (z • lineParameter F r t) g))
    (a : ∀ i, Fin (1 * twoBlockRanks r t i) → ℂˣ) {q : ℝ} (hq : 1 < q)
    {p : ℕ} [Fact p.Prime] (k : PadicField p) (Λ₀ : Eigenvalues ((r + t + 1) + 1))
    (x : Lp ℂ 2 dG)
    (hL : ∀ j f, blockSwapProfilePairing F r t (blockSwapSchemeSection F r t φ) x
      (twoBlockProfileDifference r t a q k Λ₀ j f) = 0)
    {f : S} (hne : blockSwapProfilePairing F r t (blockSwapSchemeSection F r t φ) x f ≠ 0) :
    Finset.univ.val.map (blockSwapLineClass T T' 1) =
      Finset.univ.val.map (fun j : Fin 2 =>
        (⟨r, (T.heckeDeterminantTwist (spehBlockCharacter F 2 j)).isoClass⟩ :
          PositiveRankCuspidalClass F)) ∧
      twoBlockLineEigenvalues r t a q 1 = Λ₀ ∧
      ∃ α : ℂ, ∀ u : S, blockSwapProfilePairing F r t (blockSwapSchemeSection F r t φ) x u =
        α * heightProfileEval 1 u := by
  let ψ := blockSwapSchemeSection F r t φ
  obtain ⟨U, R, hU, hdiag⟩ := exists_blockSwapPacketL2 F r t hs ψ
    (isAutomorphicOn_blockSwapSchemeSection F r t hφ hs) hcφ hsφ
  obtain ⟨b, i, D, c, M, u, R', _, hM, hshift⟩ := exists_blockSwapSourceGram_shift F r t
    hrt hT hT' hφ hs hcφ hsφ hp hcont
  let σ : H := fun _ => max R R' + 1
  have h₁ : R < σ 0 := (le_max_left R R').trans_lt (lt_add_one _)
  have h₂ : R' < σ 0 := (le_max_right R R').trans_lt (lt_add_one _)
  have he := blockSwapProfilePairing_eq_inner F r t hU x
  have hres := twoBlock_speh_of_packet_pairing r t a q k Λ₀ i D M
    (blockSwapIdentityPairing F r t φ ψ) hq hM U c
    (fun v => (hdiag σ h₁ v).2.trans (hshift σ h₂ v).2) x
    (fun j v => (he _).symm.trans (hL j v)) (f := f) ((he f) ▸ hne)
  obtain ⟨_, hclasses, hsat, α, hα⟩ := hres
  exact ⟨hclasses, hsat, α, fun v => (he v).trans (hα v)⟩

end Langlands.Global.GeneralLinearResidual
