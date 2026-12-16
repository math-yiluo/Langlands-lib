import Langlands.Covering.KazhdanPatterson.KPRankTwoOutsideCharacters
import Langlands.Covering.KazhdanPatterson.KPRankTwoLeviExact
noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj NNReal CompactlySupported
set_option autoImplicit false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Global.GeneralLinearStandardFamily Langlands.Global.RestrictionSplitCentre
  Langlands.GeneralLinear.BlockShape Langlands.Correspondence Langlands.Unramified
  Langlands.Conductor.UnramifiedPrincipalSeries CompletionPadic

variable {F : Type} [Field F] [NumberField F]
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Global.ArthurParabolicSpaces
  Langlands.Global.ArthurTruncation Langlands.Aubert.General.RepresentedParabolic

local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F)
local notation "H" => AdelicGroupPoints F G
local notation "𝓕" => family F 2
private local instance : IsAffine (G).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin 2) _
private local instance : Smooth (G).X.hom := GroupScheme.GeneralLinear.smoothStatement (Fin 2) _
attribute [local instance] StandardParabolicFamily.isClosedImmersion_p
variable (V : Finset (FinitePlace F))
local notation "W" => {v // v ∉ V}
local notation "Words" => List (W × ℕ × ℤ)

section Family
local notation "P[" T "]" => StandardParabolicFamily.P (𝓕) T
local notation "p[" T "]" => StandardParabolicFamily.p (𝓕) T
local notation "l[" T "]" => StandardParabolicFamily.l (𝓕) T
local notation "u[" T "]" => StandardParabolicFamily.iU (𝓕) T

theorem outsideParameters_at_empty (S : Langlands.Global.StandardIndex F G (𝓕).i (𝓕).ν)
    (hS : Subtype.val S = ∅) {K : Subgroup H}
    (hK : IsIwasawaCompact p[S] K) (er : (Fin 1 → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) p[S])
    {N d : ℕ} {rho : MatrixRepresentation G (Fin N)} {hs : SmoothOfRelativeDimension d (G).X.hom}
    {hc : AdelicDifferentialCommutator F G hs} {Ix : Type} {φ : Ix → H → ℂ}
    (hφ : ∀ j, IsSquareIntegrableInducedForm K hK.isCompact rho hs hc p[S] u[S] l[S] (φ j))
    (he : ∀ j, LeviEigenform p[S] l[S] (φ j)) :
    ∃ z : Ix → ℝ → W → Pair, (∀ j w, UnitaryLine (fun t => z j t w)) ∧ ∀ j (t : ℝ),
      HasOutsideType V (z j t) (hK.parameterTwist (φ j) (imaginaryParameter F P[S] (er (fun _ => t)).val)) := by
  have h : S = GeneralLinearStandardFamily.blockIndex F 2 (singletons 2) :=
    Subtype.ext (hS.trans (singletonBlockIndex_empty F).symm)
  subst S
  exact exists_outsideParameters V hK er hφ he

end Family

local notation "hG" => (StandardParabolicFamily.connectedReductive 𝓕)
local notation "hi" => (StandardParabolicFamily.maximalSplit 𝓕)
local notation "D" => (StandardParabolicFamily.coroots 𝓕)
local notation "AI" => ArthurTruncation.StandardIndex hG hi (StandardParabolicFamily.ν 𝓕)
local notation "J" => borelTruncationIndex F
local notation "P[" S "]" => Standard.parabolicScheme (StandardParabolicFamily.i 𝓕) (StandardParabolicFamily.ν 𝓕) (ArthurTruncation.StandardIndex.roots S)
local notation "M[" S "]" => Standard.leviScheme (StandardParabolicFamily.i 𝓕) (StandardParabolicFamily.ν 𝓕) (ArthurTruncation.StandardIndex.roots S)
local notation "p[" S "]" => Standard.parabolicHom (StandardParabolicFamily.i 𝓕) (StandardParabolicFamily.ν 𝓕) (ArthurTruncation.StandardIndex.roots S)
local notation "l[" S "]" => Standard.leviToParabolic (StandardParabolicFamily.i 𝓕) (StandardParabolicFamily.ν 𝓕) (ArthurTruncation.StandardIndex.roots S)
local notation "u[" S "]" => Standard.unipotentToParabolic (StandardParabolicFamily.i 𝓕) (StandardParabolicFamily.ν 𝓕) (ArthurTruncation.StandardIndex.roots S)
local notation "Λ" => ComplexCharacterParameter F P[J]
/-- A choice of unitary parameter lines shared by all admissible initial tests.
The word tests realize both the adelic action and the scalar action on the line. -/
def BorelLineWords {K : Subgroup H} (hK : ∀ S : AI, IsIwasawaCompact p[S] K)
    (er : (Fin 1 → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) p[J]) {Ix : Type}
    (φ : Ix → H → ℂ) (E : Ix → Λ → H → ℂ) : Prop :=
  ∃ z : Ix → ℝ → W → Pair, (∀ j w, UnitaryLine (fun t => z j t w)) ∧
    (∀ j (t : ℝ), HasOutsideType V (z j t) ((hK J).parameterTwist (φ j)
      (imaginaryParameter F P[J] (er (fun _ => t)).val))) ∧
    ∀ u : C_c(H, ℂ), IsLeftFiniteTestFunction F G (K.comap (ofInfinite F G).toMonoidHom) u →
      IsAdelicTestFunction F G u → LeftFixedOutside V u →
      ∃ U : Words → C_c(H, ℂ), (∀ l, IsAdelicTestFunction F G (U l)) ∧
        (∀ l, RealizesSectionWord V l u (U l)) ∧ LineWordAction hG hi J er E u U z

theorem borelLineWords {K : Subgroup H} (hK : ∀ S : AI, IsIwasawaCompact p[S] K)
    {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hs : SmoothOfRelativeDimension d (G).X.hom)
    (hc : AdelicDifferentialCommutator F G hs) (proj : ∀ S : AI, P[S] ⟶ M[S])
    (er : (Fin 1 → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) p[J]) {Ix : Type}
    (φ : Ix → H → ℂ) (E : Ix → Λ → H → ℂ)
    (hk : IsMaximalCompactSubgroup F G K) (hr : IsClosedSubgroup rho)
    (hφ : ∀ j, IsSquareIntegrableInducedForm K (hK J).isCompact rho hs hc p[J] u[J] l[J] (φ j))
    (he : ∀ j, LeviEigenform p[J] l[J] (φ j))
    (ha : ∀ (j : Ix) (f : C_c(H, ℂ)), IsLeftFiniteTestFunction F G (K.comap (ofInfinite F G).toMonoidHom) f →
      ∃ B : Λ → H → ℂ, Nonempty (StandardExpansion hG hi D J hK rho hs hc proj (φ j) f B) ∧
        ∀ t : RealCharacterParameter F P[J], ∀ g,
          rightConvolution F G f (E j (imaginaryParameter F P[J] t)) g = B (imaginaryParameter F P[J] t) g) :
    BorelLineWords V hK er φ E := by
  obtain ⟨z,hz,ht⟩ := outsideParameters_at_empty V (familyIndex (𝓕) J)
    (borelTruncationIndex_roots F) (hK J) er hφ he
  refine ⟨z, hz, ht, fun u hu htest hf => ?_⟩
  exact exists_lineWordTests V hG hi (𝓕).generic D J hK rho hs hc proj er hk hr ha hu htest hf
    (fun j => (hφ j).1.2.1.1) ht

end Langlands.KazhdanPatterson.RankTwoMoments
