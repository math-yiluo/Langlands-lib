import Langlands.Covering.KazhdanPatterson.KPRankTwoBorelFiniteSpan
import Langlands.Covering.KazhdanPatterson.KPRankTwoBorelPoleLocal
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
set_option quotPrecheck false
variable (S : Langlands.Global.StandardIndex F (GroupScheme.GeneralLinear.groupScheme (Fin 2)
  (CommRingCat.of F)) (family F 2).i (family F 2).ν)
local notation "det₀" => ordinaryDeterminant F
local notation "Λ" => ComplexCharacterParameter F P[S]

private theorem borelTwist_span_leftFinite (hS : Subtype.val S = ∅) {K : Subgroup H}
    (hK : IsIwasawaCompact p[S] K) (hk : IsMaximalCompactSubgroup F G K)
    {I : Type*} {φ : I → H → ℂ} {ξ : I → Ideles F →* ℂˣ}
    (ht : ∀ j, BorelTwist S (φ j) (ξ j)) (hc : ∀ j, Continuous (φ j))
    {f : H → ℂ} (hf : IsLeftFiniteTestFunction F G (K.comap (ofInfinite F G).toMonoidHom) f) :
    FiniteDimensional ℂ (Submodule.span ℂ (range (fun z : I × Λ =>
      characterMultiple ((ξ z.1).comp (det₀).toMonoidHom)⁻¹ (hK.inducedConvolution z.2 f (φ z.1))))) := by
  have hl : Nonempty (CompactDeterminantLift p[S] K (det₀).toMonoidHom) := by
    have he : S = GeneralLinearStandardFamily.blockIndex F 2 (singletons 2) :=
      Subtype.ext (hS.trans (singletonBlockIndex_empty F).symm)
    subst S
    exact exists_compactDeterminantLift F hk
  obtain ⟨L⟩ := hl
  exact L.convolution_span_leftFinite hK hk φ ξ hc (fun j => (ht j).2) hf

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
local notation "α₀" => Subtype.val (borelRoot F)
local notation "ι₀" => StandardParabolicFamily.i 𝓕
local notation "ν₀" => StandardParabolicFamily.ν 𝓕
local notation "X₁" => (Fin 1 → ℝ)
local notation "I₀" => familyIndex 𝓕 J
attribute [local instance] StandardParabolicFamily.closedU
set_option quotPrecheck false
private theorem borel_vector_squareLocal_leftFinite {K : Subgroup H} (hK : ∀ S : AI, IsIwasawaCompact p[S] K)
    {d : ℕ} (hs : SmoothOfRelativeDimension d (G).X.hom)
    (hc : AdelicDifferentialCommutator F G hs) (proj : ∀ S : AI, P[S] ⟶ M[S])
    (er : X₁ ≃ₗ[ℝ] relativeParameterSpace (F := F) p[J]) (L : ∀ S : AI, LeviChart hG hi S hK)
    (hk : IsMaximalCompactSubgroup F G K) (hp : l[J] ≫ proj J = 𝟙 _)
    (hL : ChartL2 hG hi J hK std hs hc (L J)) {I : Type} {φ : I → H → ℂ}
    (hφ : ∀ j, IsSquareIntegrableInducedForm K (hK J).isCompact std hs hc p[J] u[J] l[J] (φ j))
    (ht : ∀ j, BorelDeterminantType I₀ (φ j))
    (hb : LocalBessel (Measure.haar : Measure H) φ)
    {f : C_c(H, ℂ)} (hf : IsLeftFiniteTestFunction F G (K.comap (ofInfinite F G).toMonoidHom) f)
    {B : I → Λ → H → ℂ} (A : ∀ j, StandardExpansion hG hi D J hK std hs hc proj (φ j) f (B j))
    (b : Bool) (σ : ∀ j, Fin ((A j).size J))
    (hσ : ∀ j y, realWeylParameter l[J] ((A j).cw J (σ j)) (proj J) (er y) = (er (lineAction b y)).val) :
    VectorSquareLocal (fun j => weylVector hG hi D J hK std hs hc proj er L hL (A j) (σ j)) := by
  obtain ⟨ξ,hξ⟩ := exists_borelTwists I₀ (borelTruncationIndex_roots F) (hK J) φ
    (fun j => (hφ j).1.1) ht
  have hfin := borelTwist_span_leftFinite I₀ (borelTruncationIndex_roots F) (hK J) hk hξ
    (fun j => (hφ j).1.2.1.1) hf
  obtain ⟨m,v,x,a,c,hv,he,hm,hconv⟩ := exists_convolutionCoordinates hG hi D J hK std hs hc
    proj A (ω := fun j => (ξ j).comp (ordinaryDeterminant F).toMonoidHom) (fun j => (hξ j).1) hfin
  have h : SampledTwistExpansion hG hi J hK std hs hc φ f :=
    ⟨fun j => (ξ j).comp (ordinaryDeterminant F).toMonoidHom, m,v,x,a,c,
      fun j => (hξ j).1, hv,he,hm,hconv⟩
  have hr : IsClosedSubgroup std := by
    change IsClosedImmersion (𝟙 (G).X.left)
    infer_instance
  exact SampledTwistExpansion.weylVector_squareLocal hG hi (𝓕).generic D J hK std hs hc proj
    er L hL hk hr hp h hb A b σ hσ

/-- Absolute convergence at the origin and summable local difference bounds
for either crossed Weyl coefficient of two left-finite tests. -/
theorem borelPoleLocal_leftFinite {K : Subgroup H} (hK : ∀ S : AI, IsIwasawaCompact p[S] K)
    {d : ℕ} (hs : SmoothOfRelativeDimension d (G).X.hom)
    (hc : AdelicDifferentialCommutator F G hs) (proj : ∀ S : AI, P[S] ⟶ M[S])
    (er : X₁ ≃ₗ[ℝ] relativeParameterSpace (F := F) p[J]) (L : ∀ S : AI, LeviChart hG hi S hK)
    (Z : CentreChart (F := F) (i := ι₀)) (hk : IsMaximalCompactSubgroup F G K)
    (hp : l[J] ≫ proj J = 𝟙 _) (hL : ChartL2 hG hi J hK std hs hc (L J))
    {I : Type} (e : HilbertBasis I ℂ (inducedHilbertSpace K (hK J).isCompact std hs hc p[J] u[J] l[J]
      (L J).measure (L J).e (L J).β)) {φ : I → H → ℂ}
    (hφ : ∀ j, IsSquareIntegrableInducedForm K (hK J).isCompact std hs hc p[J] u[J] l[J] (φ j) ∧
      ⇑(e j : Lp ℂ 2 (inducedL2Measure K (hK J).isCompact l[J] (L J).measure (L J).e (L J).β))
        =ᵐ[inducedL2Measure K (hK J).isCompact l[J] (L J).measure (L J).e (L J).β]
        inducedRestriction K p[J] l[J] (φ j))
    (hφe : ∀ j, LeviEigenform p[J] l[J] (φ j))
    {u v : C_c(H, ℂ)}
    (hu : IsLeftFiniteTestFunction F G (K.comap (ofInfinite F G).toMonoidHom) u)
    (hv : IsLeftFiniteTestFunction F G (K.comap (ofInfinite F G).toMonoidHom) v)
    {B B' : I → Λ → H → ℂ} (A : ∀ j, StandardExpansion hG hi D J hK std hs hc proj (φ j) u (B j))
    (A' : ∀ j, StandardExpansion hG hi D J hK std hs hc proj (φ j) v (B' j))
    (b : Bool) (σ : ∀ j, Fin ((A j).size J)) (σ' : ∀ j, Fin ((A' j).size J))
    (hσ : ∀ j y, realWeylParameter l[J] ((A j).cw J (σ j)) (proj J) (er y) = (er (lineAction b y)).val)
    (hσ' : ∀ j y, realWeylParameter l[J] ((A' j).cw J (σ' j)) (proj J) (er y) = (er (lineAction (!b) y)).val) :
    PoleLocal (fun j t => weylGram hG hi D J hK std hs hc proj (fun S => (L S).measure) (fun S => (L S).n)
      (fun S => (L S).e) (fun S => (L S).β) Z.c (A j) (A' j) (corootPath (L J).e er) (σ j) (σ' j) t t) := by
  let T : Set I := {j | BorelDeterminantType I₀ (φ j)}
  refine PoleLocal.of_support T (fun j hj t => ?_) ?_
  · exact borelWeyl_support hK hs hc proj er L Z hk hp hL (hφ j).1 (hφe j) hj
      (A j) (A' j) b (σ j) (σ' j) (hσ j) (hσ' j) t t
  have := (L J).haar
  have ho := inducedOrthonormal_of_basis p[J] l[J] (hK J) (L J).measure (L J).e (L J).β
    (φ := fun j : T => φ j) (L J).weight.1 hL.1 e Subtype.val Subtype.val_injective
    (fun j => (hφ j).2)
  have hmul := (𝓕).isIso_subgroupMultiplication_levi_radical I₀
  have hb : LocalBessel (Measure.haar : Measure H) (fun j : T => φ j) :=
    InducedOrthonormal.localBessel ((𝓕).p I₀) ((𝓕).l I₀) (hK J) (L J).measure (L J).e (L J).β ho
      ((𝓕).isCompatible I₀).levi ((𝓕).isUnipotentRadical I₀) ((𝓕).isCompatible I₀).splitComponent
      ((𝓕).isSplitTorus_splitComponent I₀) hp (L J).compat (L J).weight.1 (L J).weight.2.1 hL.1
      (L J).weight.2.2 (fun j => (hφ j).1)
  have hu' := borel_vector_squareLocal_leftFinite hK hs hc proj er L hk hp hL (φ := fun j : T => φ j)
    (fun j => (hφ j).1) (fun j => j.property) hb hu (fun j => A j) b (fun j => σ j) (fun j => hσ j)
  have hv' := borel_vector_squareLocal_leftFinite hK hs hc proj er L hk hp hL (φ := fun j : T => φ j)
    (fun j => (hφ j).1) (fun j => j.property) hb hv (fun j => A' j) (!b) (fun j => σ' j) (fun j => hσ' j)
  simp only [weylGram_inner hG hi D J hK std hs hc proj er L Z hL]
  exact hv'.inner hu' _

end Langlands.KazhdanPatterson.RankTwoMoments
