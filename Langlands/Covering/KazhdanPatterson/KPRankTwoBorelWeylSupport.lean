import Langlands.Covering.KazhdanPatterson.KPRankTwoDiagonalWeyl
import Langlands.Covering.KazhdanPatterson.KPRankTwoBorelAsymptotic
noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj NNReal CompactlySupported
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 300000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Global.GeneralLinearStandardFamily Langlands.Global.RestrictionSplitCentre
  Langlands.GeneralLinear.BlockShape Langlands.Correspondence Langlands.Unramified
  Langlands.Conductor.UnramifiedPrincipalSeries CompletionPadic

open Langlands.Automorphic.GroupSchemeFunctions Langlands.Global.ArthurParabolicSpaces
  Langlands.Global.ArthurTruncation Langlands.Aubert.General.RepresentedParabolic

variable {F : Type} [Field F] [NumberField F]
local notation "G" => GroupScheme.GeneralLinear.groupScheme (Fin 2) (CommRingCat.of F)
local notation "H" => AdelicGroupPoints F G
local notation "𝓕" => family F 2
private local instance : IsAffine (G).X.left :=
  GroupScheme.GeneralLinear.isAffine_groupScheme (Fin 2) _
private local instance : Smooth (G).X.hom := GroupScheme.GeneralLinear.smoothStatement (Fin 2) _
attribute [local instance] StandardParabolicFamily.isClosedImmersion_p
open Filter Langlands.GroupScheme.RealTorusSpace
open scoped Classical Real _root_.Topology
attribute [local irreducible] inducedHilbertSpace relativeSymmetricFamilySpace

/-- It suffices to verify the local pole estimates on a set supporting the coefficients. -/
theorem PoleLocal.of_support {I : Type} {c : I → ℝ → ℂ} (S : Set I)
    (hs : ∀ i, i ∉ S → ∀ t, c i t = 0) (h : PoleLocal (fun i : S => c i)) : PoleLocal c := by
  obtain ⟨h₀,B,hB,hb⟩ := h
  let b (i : I) := if hi : i ∈ S then B ⟨i,hi⟩ else 0
  refine ⟨(summable_subtype_and_compl (s := S)).mp ⟨h₀, ?_⟩, b,
    (summable_subtype_and_compl (s := S)).mp ⟨?_, ?_⟩, ?_⟩
  · exact summable_zero.congr fun i => (hs _ i.property 0).symm
  · exact hB.congr fun i => by simp [b, i.property]
  · exact summable_zero.congr fun i => by simp [b, show i.val ∉ S from i.property]
  · intro i t ht
    by_cases hi : i ∈ S
    · simpa only [b, dite_eq_left hi] using hb ⟨i,hi⟩ t ht
    · simp [b, hi, hs i hi]

section Family
local notation "P[" T "]" => StandardParabolicFamily.P (𝓕) T
local notation "M[" T "]" => StandardParabolicFamily.M (𝓕) T
local notation "p[" T "]" => StandardParabolicFamily.p (𝓕) T
local notation "l[" T "]" => StandardParabolicFamily.l (𝓕) T
local notation "u[" T "]" => StandardParabolicFamily.iU (𝓕) T
set_option quotPrecheck false
local notation "W" => (Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ (GroupScheme.GeneralLinear.groupScheme
  (Fin 2) (CommRingCat.of F)).X)
variable (S : Langlands.Global.StandardIndex F (GroupScheme.GeneralLinear.groupScheme (Fin 2)
  (CommRingCat.of F)) (family F 2).i (family F 2).ν)

/-- The normalized inducing character is the restriction of a unitary
character of the determinant. -/
def BorelDeterminantType (φ : H → ℂ) : Prop :=
  ∃ (χ : AdelicGroupPoints F M[S] →* ℂˣ) (ξ : Ideles F →* ℂˣ),
    IsInducingCharacter p[S] l[S] φ χ ∧ (∀ a, ‖(ξ a : ℂ)‖ = 1) ∧
    ∀ m, χ m = ξ (AdelicGL.determinant F 2 (GeneralLinearGroupPoints.adelicHomeomorph F 2
      (map F P[S] G p[S] (map F M[S] P[S] l[S] m))))

/-- For the empty standard index, opposite signs separate any inducing
character of a section outside the determinant family. -/
theorem exists_separating_element (hS : Subtype.val S = ∅)
    (pr : P[S] ⟶ M[S]) (er : (Fin 1 → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) p[S])
    {φ : H → ℂ} {χ : AdelicGroupPoints F M[S] →* ℂˣ} (hχ : IsInducingCharacter p[S] l[S] φ χ)
    (hn : ¬ BorelDeterminantType S φ) {w w' : W} {c c' : M[S] ⟶ M[S]}
    (hw : IsWeylConjugation p[S] l[S] p[S] l[S] w c)
    (hw' : IsWeylConjugation p[S] l[S] p[S] l[S] w' c') (b : Bool)
    (he : ∀ y, realWeylParameter l[S] c pr (er y) = (er (lineAction b y)).val)
    (he' : ∀ y, realWeylParameter l[S] c' pr (er y) = (er (lineAction (!b) y)).val) :
    ∃ m : normOneSubgroup F M[S], weylCharacter c χ m ≠ weylCharacter c' χ m := by
  have h : S = GeneralLinearStandardFamily.blockIndex F 2 (singletons 2) :=
    Subtype.ext (hS.trans (singletonBlockIndex_empty F).symm)
  subst S
  refine exists_distinct_weylCharacter F pr hw hw' ?_ hχ.2.2.1 ?_
  · cases b
    · exact weylParameter_ne_of_opposite F pr er he he'
    · exact (weylParameter_ne_of_opposite F pr er he' he).symm
  · intro heq
    exact hn ⟨χ, diagonalComponent F χ 0, hχ,
      fun a => hχ.2.1 (diagonalLevi F (Pi.mulSingle 0 a)), diagonalComponent_det F heq⟩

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
local notation "std" => MatrixRepresentation.standard (Fin 2) (CommRingCat.of F)
local notation "ι₀" => StandardParabolicFamily.i 𝓕
local notation "ν₀" => StandardParabolicFamily.ν 𝓕
local notation "X₁" => (Fin 1 → ℝ)

/-- Both crossed coefficients are supported on determinant types. -/
theorem borelWeyl_support {K : Subgroup H} (hK : ∀ S : AI, IsIwasawaCompact p[S] K)
    {d : ℕ} (hs : SmoothOfRelativeDimension d (G).X.hom)
    (hc : AdelicDifferentialCommutator F G hs) (proj : ∀ S : AI, P[S] ⟶ M[S])
    (er : X₁ ≃ₗ[ℝ] relativeParameterSpace (F := F) p[J]) (L : ∀ S : AI, LeviChart hG hi S hK)
    (Z : CentreChart (F := F) (i := ι₀)) (hk : IsMaximalCompactSubgroup F G K)
    (hp : l[J] ≫ proj J = 𝟙 _) (hL : ChartL2 hG hi J hK std hs hc (L J))
    {φ : H → ℂ} (hφ : IsSquareIntegrableInducedForm K (hK J).isCompact std hs hc p[J] u[J] l[J] φ)
    (hφe : LeviEigenform p[J] l[J] φ) (hn : ¬ BorelDeterminantType (familyIndex 𝓕 J) φ)
    {u v : C_c(H, ℂ)} {B B' : Λ → H → ℂ}
    (A : StandardExpansion hG hi D J hK std hs hc proj φ u B)
    (A' : StandardExpansion hG hi D J hK std hs hc proj φ v B')
    (b : Bool) (t : Fin (A.size J)) (t' : Fin (A'.size J))
    (he : ∀ y, realWeylParameter l[J] (A.cw J t) (proj J) (er y) = (er (lineAction b y)).val)
    (he' : ∀ y, realWeylParameter l[J] (A'.cw J t') (proj J) (er y) = (er (lineAction (!b) y)).val)
    (a a' : ℝ) :
    weylGram hG hi D J hK std hs hc proj (fun S => (L S).measure) (fun S => (L S).n)
      (fun S => (L S).e) (fun S => (L S).β) Z.c A A' (corootPath (L J).e er) t t' a a' = 0 := by
  have hr : IsClosedSubgroup std := by
    change IsClosedImmersion (𝟙 (G).X.left)
    infer_instance
  let I := familyIndex (𝓕) J
  obtain ⟨χ,hχ⟩ := hφe.inducingCharacter ((𝓕).isCompatible I).levi.isConnectedReductive hφ.2.1 hφ.1.1
  obtain ⟨m,hm⟩ := exists_separating_element I (borelTruncationIndex_roots F) (proj J) er hχ hn
    (A.hw J t) (A'.hw J t') b he he'
  exact weylGram_eq_zero_of_character hG hi (𝓕).generic D J hK std hs hc proj A er L Z hL
    (borelLevi_commute F) A' hk hr hp hχ hχ t t' a a' m hm

end Langlands.KazhdanPatterson.RankTwoMoments
