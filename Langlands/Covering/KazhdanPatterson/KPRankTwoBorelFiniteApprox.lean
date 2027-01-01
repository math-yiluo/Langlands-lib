import Langlands.Covering.KazhdanPatterson.KPRankTwoBorelTwistSpeed
import Langlands.Covering.KazhdanPatterson.KPLineGramFiniteProof
import Langlands.Covering.KazhdanPatterson.KPRankTwoWeylClosureStatement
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

private theorem ExactDiagonal.coefficients {R₀ : ℝ} {P : ℝ → ℝ → ℝ → ℂ}
    {a b c d : ℝ → ℝ → ℂ} (h : ExactDiagonal R₀ P a b c d) {t : ℝ} (ht : t ≠ 0) :
    ∃ A B C D' : ℂ, (C ≠ 0 ∨ D' ≠ 0 → c t t ≠ 0 ∨ d t t ≠ 0) ∧
    ∀ R : ℝ, R₀ < R → P R t t = (R : ℂ)*A + B +
      Complex.exp (↑(2 * R * t) * Complex.I) * C - Complex.exp (↑(2 * -R * t) * Complex.I) * D' := by
  let k := (π : ℂ) / (2 * π * Complex.I * t)
  refine ⟨2 * a t t, (deriv (fun x => a x t) t - deriv (fun x => b x t) t) / Complex.I,
    k * c t t, k * d t t, fun hn => hn.imp (right_ne_zero_of_mul ·) (right_ne_zero_of_mul ·), ?_⟩
  intro R hR
  have hp : (π : ℂ) ≠ 0 := by exact_mod_cast Real.pi_ne_zero
  have he : 2 * (π : ℂ) * Complex.I * (↑(R / π) : ℂ) * t = ↑(2 * R * t) * Complex.I := by
    push_cast
    field_simp
  have he' : -(↑(2 * R * t) * Complex.I) = ↑(2 * -R * t) * Complex.I := by push_cast; ring
  rw [h R hR t ht, pairedPole, he, he']
  dsimp only [k]
  push_cast
  ring

/-- Simultaneous finite sampling on the coroot ray yields the constrained
Weyl profiles for arbitrary smooth kernels. -/
theorem borelFiniteApprox {K : Subgroup H} (hK : ∀ S : AI, IsIwasawaCompact p[S] K)
    {d : ℕ} (hs : SmoothOfRelativeDimension d (G).X.hom)
    (hc : AdelicDifferentialCommutator F G hs) (proj : ∀ S : AI, P[S] ⟶ M[S])
    (er : X₁ ≃ₗ[ℝ] relativeParameterSpace (F := F) p[J])
    (hρ : Function.Bijective (restrictToTorus F ι₀ ν₀ ∅))
    (hK₀ : IsIwasawaCompact (Standard.parabolicHom ι₀ ν₀ ∅) K)
    (L : ∀ S : AI, LeviChart hG hi S hK) (Z : CentreChart (F := F) (i := ι₀))
    (hk : IsMaximalCompactSubgroup F G K) (hp : l[J] ≫ proj J = 𝟙 _)
    (hL : ChartL2 hG hi J hK std hs hc (L J))
    (hEx : ExactPairings hG hi D J hK std hs hc proj er hρ hK₀ L α₀)
    {I : Type} [MeasurableSpace I] [MeasurableSingletonClass I] [Countable I]
    {φ : I → H → ℂ} {E : I → Λ → H → ℂ} {κ : ℝ}
    (hφ : ∀ j, IsSquareIntegrableInducedForm K (hK J).isCompact std hs hc p[J] u[J] l[J] (φ j))
    (hne : ∀ j, φ j ≠ 0) (he : ∀ j, LeviEigenform p[J] l[J] (φ j))
    (ha : ∀ (j : I) (f : C_c(H, ℂ)), IsLeftFiniteTestFunction F G (K.comap (ofInfinite F G).toMonoidHom) f →
      ∃ B : Λ → H → ℂ, Nonempty (StandardExpansion hG hi D J hK std hs hc proj (φ j) f B) ∧
        ∀ t : RealCharacterParameter F P[J], ∀ g,
          rightConvolution F G f (E j (imaginaryParameter F _ t)) g = B (imaginaryParameter F _ t) g)
    (hE : EisensteinLineExpansion hG er κ E)
    (V : Finset (FinitePlace F)) (w : {v // v ∉ V}) {z : I → ℝ → {v // v ∉ V} → Pair}
    (hz : ∀ j (t : ℝ), HasOutsideType V (z j t)
      ((hK J).parameterTwist (φ j) (imaginaryParameter F P[J] (er (fun _ => t)).val)))
    {u v : C_c(H, ℂ)} (hu : IsAdelicTestFunction F G u) (hv : IsAdelicTestFunction F G v) :
    let B := fun (f : C_c(H, ℂ)) j x => rightConvolution F G f (E j x)
    ∃ s R₀ : ℝ, KPFiniteWeylApprox (fun j t => z j t w) s R₀
      (lineGram hG hi D J hK er hρ hK₀ L Z (corootVector D α₀) (B u) (B v)) := by
  intro B
  have hr : IsClosedSubgroup std := by
    change IsClosedImmersion (𝟙 (G).X.left)
    infer_instance
  have hα := simpleRoots_singleton (𝓕) (borelRoot F) (borelRoot_unique F)
  have hY := corootRay_positive D α₀ hα α₀ (by rw [hα]; exact Set.mem_singleton _)
  obtain ⟨s,hspeed⟩ := borelTwistSpeed V w (familyIndex (𝓕) J) (borelTruncationIndex_roots F) (hK J) er
  obtain ⟨R₁,h₁⟩ := hEx Z
  obtain ⟨R₂,h₂⟩ := kpLineGramFinite F G _ ι₀ ν₀ hG hi (𝓕).generic D J K hK hk er hρ hK₀ L Z α₀
    (corootVector D α₀) hα hY 2 std (by decide) hr I κ E hE u v hu hv
  refine ⟨s, max R₁ R₂, fun S hS => ?_⟩
  filter_upwards [volume.ae_ne (0 : ℝ), h₂ S (fun R hR => (le_max_right _ _).trans_lt (hS R hR))]
    with t ht hi' j ε hε
  obtain ⟨f,g,_,hf,_,hg,hfg⟩ := hi' j
  obtain ⟨B₁,⟨A₁⟩,hb₁⟩ := ha j f hf
  obtain ⟨B₂,⟨A₂⟩,hb₂⟩ := ha j g hg
  obtain ⟨σ,τ,hσ,hτ,_,_,hdiag⟩ := h₁ A₁ A₂
  obtain ⟨a,b,c,d',hsupp,hval⟩ := hdiag.coefficients ht
  refine ⟨a,b,c,d',fun hn => hspeed (φ j) (z j) ?_ (hne j) (hφ j).1.1 (hz j) t, fun R hR => ?_⟩
  · by_contra hn'
    have hw := borelWeyl_support hK hs hc proj er L Z hk hp hL (hφ j) (he j) hn' A₁ A₂
    rcases hsupp hn with h | h
    · exact h (hw false (σ false) (τ true) (hσ false) (hτ true) t t)
    · exact h (hw true (σ true) (τ false) (hσ true) (hτ false) t t)
  · have hEq : lineGram hG hi D J hK er hρ hK₀ L Z (corootVector D α₀) (B u) (B v) R j t =
        (R : ℂ)*a + b + Complex.exp (↑(2 * R * t) * Complex.I) * c -
          Complex.exp (↑(2 * -R * t) * Complex.I) * d' := by
      refine (hfg R hR).symm.trans (Eq.trans ?_ (hval R ((le_max_left _ _).trans_lt (hS R hR))))
      simp only [lineGram, truncatedGram, truncatedPath, corootPath_apply, hb₁, hb₂]
    change ‖lineGram hG hi D J hK er hρ hK₀ L Z (corootVector D α₀) (B u) (B v) R j t - _‖ < ε
    rw [hEq, sub_self, norm_zero]
    exact hε

end Langlands.KazhdanPatterson.RankTwoMoments
