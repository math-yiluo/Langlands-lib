import Langlands.Covering.KazhdanPatterson.KPRankTwoCompactDeterminantLift
import Langlands.Global.AdelicParabolicSliceAutomorphyReduction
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
section Family
local notation "P[" T "]" => StandardParabolicFamily.P (𝓕) T
local notation "M[" T "]" => StandardParabolicFamily.M (𝓕) T
local notation "p[" T "]" => StandardParabolicFamily.p (𝓕) T
local notation "l[" T "]" => StandardParabolicFamily.l (𝓕) T
local notation "u[" T "]" => StandardParabolicFamily.iU (𝓕) T
set_option quotPrecheck false
variable (S : Langlands.Global.StandardIndex F (GroupScheme.GeneralLinear.groupScheme (Fin 2)
  (CommRingCat.of F)) (family F 2).i (family F 2).ν)
local notation "δ" => parameterPower F P[S] (halfModulusParameter F P[S])
local notation "toG" => map F P[S] G p[S]
local notation "toM" => map F M[S] P[S] l[S]
local notation "det₀" => ordinaryDeterminant F
local notation "U" => StandardParabolicFamily.U (𝓕) S
local notation "toU" => map F U G (u[S] ≫ p[S])
local notation "Left" => IsLeftInvariantUnder F G (parabolicQuotientSubgroup F p[S] u[S] l[S])

/-- Full parabolic covariance with a unitary automorphic determinant twist. -/
def BorelTwist (φ : H → ℂ) (ξ : Ideles F →* ℂˣ) : Prop :=
  IsAutomorphicTwist (ξ.comp (det₀).toMonoidHom) ∧
    ∀ q g, φ (toG q * g) = δ q * (ξ (det₀ (toG q)) : ℂ) * φ g

private theorem borel_leviProjection_modulus {K : Subgroup H} (hK : IsIwasawaCompact p[S] K)
    (q : AdelicGroupPoints F P[S]) : δ q = δ (toM ((𝓕).leviProjection S q)) := by
  obtain ⟨u,hu⟩ := ParabolicSliceAutomorphy.exists_map_eq_radical_mul_leviProjection 𝓕 S q
  apply mul_right_cancel₀ (hK.heightPower_ne_zero (halfModulusParameter F P[S]) 1)
  rw [← hK.heightPower_map_mul, ← hK.heightPower_map_mul, hu, mul_assoc,
    hK.heightPower_unipotent_mul ((𝓕).isUnipotentRadical S).1.isUnipotent,
    map_comp_apply_of_hom]

/-- The radical contributes neither a determinant nor a height factor. -/
theorem BorelDeterminantType.borelTwist (hS : Subtype.val S = ∅) {K : Subgroup H}
    (hK : IsIwasawaCompact p[S] K) {φ : H → ℂ} (hφ : Left φ) (h : BorelDeterminantType S φ) :
    ∃ ξ, BorelTwist S φ ξ := by
  have : S = GeneralLinearStandardFamily.blockIndex F 2 (singletons 2) :=
    Subtype.ext (hS.trans (singletonBlockIndex_empty F).symm)
  obtain ⟨χ,ξ,hχ,hn,he⟩ := h
  refine ⟨ξ, ?_, fun q g => ?_⟩
  · subst S
    obtain ⟨hc,hr⟩ := determinant_character_properties F (ξ := ξ) hχ he
    refine ⟨hc.comp (det₀).continuous, fun g => hn _, fun g => ?_, fun {V} hV j u => ?_⟩
    · change ξ (det₀ (rational F G g)) = 1
      rw [ordinaryDeterminant_rational, hr]
    · change ξ (det₀ (map F V G j u)) = 1
      rw [ordinaryDeterminant_unipotent F hV, map_one]
  · obtain ⟨u,hu⟩ := ParabolicSliceAutomorphy.exists_map_eq_radical_mul_leviProjection 𝓕 S q
    have hm : toU u ∈ parabolicQuotientSubgroup F p[S] u[S] l[S] :=
      Subgroup.mem_sup_left (show toU u ∈ parabolicUnipotentImage F p[S] u[S] from ⟨u,rfl⟩)
    rw [hu, mul_assoc, hφ _ hm, map_mul (det₀),
      ordinaryDeterminant_unipotent F ((𝓕).isUnipotentRadical S).1.isUnipotent, one_mul,
      map_comp_apply_of_hom, hχ.2.2.2.2, he, borel_leviProjection_modulus S hK q]
    rfl

/-- Choose the same twists for every test function before forming coordinates. -/
theorem exists_borelTwists (hS : Subtype.val S = ∅) {K : Subgroup H}
    (hK : IsIwasawaCompact p[S] K) {I : Type*} (φ : I → H → ℂ)
    (hφ : ∀ j, Left (φ j)) (ht : ∀ j, BorelDeterminantType S (φ j)) :
    ∃ ξ : I → Ideles F →* ℂˣ, ∀ j, BorelTwist S (φ j) (ξ j) := by
  exact Classical.axiomOfChoice fun j => (ht j).borelTwist S hS hK (hφ j)

local notation "Λ" => ComplexCharacterParameter F P[S]

theorem borelTwist_span (hS : Subtype.val S = ∅) {K : Subgroup H}
    (hK : IsIwasawaCompact p[S] K) (hk : IsMaximalCompactSubgroup F G K)
    {I : Type*} {φ : I → H → ℂ} {ξ : I → Ideles F →* ℂˣ}
    (ht : ∀ j, BorelTwist S (φ j) (ξ j)) {f : H → ℂ} (hf : IsAdelicTestFunction F G f)
    (hfi : ∀ k, ofInfinite F G k ∈ K → ∀ g, f (ofInfinite F G k * g) = f g) :
    FiniteDimensional ℂ (Submodule.span ℂ (range (fun z : I × Λ =>
      characterMultiple ((ξ z.1).comp (det₀).toMonoidHom)⁻¹ (hK.inducedConvolution z.2 f (φ z.1))))) := by
  have hl : Nonempty (CompactDeterminantLift p[S] K (det₀).toMonoidHom) := by
    have he : S = GeneralLinearStandardFamily.blockIndex F 2 (singletons 2) :=
      Subtype.ext (hS.trans (singletonBlockIndex_empty F).symm)
    subst S
    exact exists_compactDeterminantLift F hk
  obtain ⟨L⟩ := hl
  exact L.convolution_span hK φ ξ (fun j => (ht j).2)
    (CompactDeterminantLift.eventually_left_fixed hk hf hfi)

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
local notation "I₀" => familyIndex 𝓕 J
open Langlands.Analysis.Meromorphic

/-- Common finite coordinates in the Borel determinant family, with coefficients
computed by a fixed sampling matrix for each left invariant test. -/
theorem borelCoordinates {K : Subgroup H} (hK : ∀ S : AI, IsIwasawaCompact p[S] K)
    {d : ℕ} (hs : SmoothOfRelativeDimension d (G).X.hom)
    (hc : AdelicDifferentialCommutator F G hs) (proj : ∀ S : AI, P[S] ⟶ M[S])
    (hk : IsMaximalCompactSubgroup F G K) {I : Type*} {φ : I → H → ℂ}
    {ξ : I → Ideles F →* ℂˣ} (ht : ∀ j, BorelTwist I₀ (φ j) (ξ j))
    {f : C_c(H, ℂ)} (hf : IsAdelicTestFunction F G f)
    (hfi : ∀ k, ofInfinite F G k ∈ K → ∀ g, f (ofInfinite F G k * g) = f g)
    {B : I → Λ → H → ℂ} (A : ∀ j, StandardExpansion hG hi D J hK std hs hc proj (φ j) f (B j)) :
    let ω := fun j => (ξ j).comp (ordinaryDeterminant F).toMonoidHom
    ∃ (m : ℕ) (v : Fin m → H → ℂ) (x : Fin m → H) (a : Fin m → Fin m → ℂ)
      (b : I → Fin m → Λ → ℂ), (∀ r, TwistedInducedForm hG hi J hK std hs hc (v r)) ∧
      (∀ j r lam, b j r lam = ∑ s, characterMultiple (ω j)⁻¹
        ((hK J).inducedConvolution lam f (φ j)) (x s) * a r s) ∧
      (∀ j r, IsMeromorphicInCoordinatesOn (b j r) univ) ∧
      ∀ j lam, (hK J).inducedConvolution lam f (φ j) =
        characterMultiple (ω j) (fun g => ∑ r, b j r lam * v r g) := by
  exact exists_convolutionCoordinates hG hi D J hK std hs hc proj A (fun j => (ht j).1)
    (borelTwist_span I₀ (borelTruncationIndex_roots F) (hK J) hk ht hf hfi)

end Langlands.KazhdanPatterson.RankTwoMoments
