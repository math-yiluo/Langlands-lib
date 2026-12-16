import Langlands.Covering.KazhdanPatterson.KPRankTwoBorelWords
import Langlands.Covering.KazhdanPatterson.KPRankTwoHeckeCutoff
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

variable (F : Type) [Field F] [NumberField F]
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Global.ArthurParabolicSpaces
  Langlands.Global.ArthurTruncation Langlands.Aubert.General.RepresentedParabolic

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

/-- Ordinary Borel expansion with a common height cutoff and spectral basis.
The two local bounds in the implication concern just the original pair of tests. -/
def BorelAsymptotic : Prop :=
  ∃ (d : ℕ) (hs : SmoothOfRelativeDimension d (G).X.hom) (hc : AdelicDifferentialCommutator F G hs)
    (K : Subgroup H) (hK : ∀ S : AI, IsIwasawaCompact p[S] K)
    (hK₀ : IsIwasawaCompact (Standard.parabolicHom ι₀ ν₀ ∅) K)
    (hρ : Function.Bijective (restrictToTorus F ι₀ ν₀ ∅)) (proj : ∀ S : AI, P[S] ⟶ M[S])
    (er : X₁ ≃ₗ[ℝ] relativeParameterSpace (F := F) p[J]) (L : ∀ S : AI, LeviChart hG hi S hK)
    (Z : CentreChart (F := F) (i := ι₀)),
    IsMaximalCompactSubgroup F G K ∧ (∀ S : AI, l[S] ≫ proj S = 𝟙 _) ∧
    (∀ y, realParameterPairing F P[J] (er y).val (toCharacterDual F ι₀ ν₀ (J).roots (corootVector D α₀)) = y 0) ∧
    ChartL2 hG hi J hK std hs hc (L J) ∧
    ExactPairings hG hi D J hK std hs hc proj er hρ hK₀ L α₀ ∧
    let C := canonicalHeightCutoff hG hi hK₀ hρ α₀ (corootVector D α₀)
    (∀ R, MeasurableSet (C R)) ∧ (∀ R, IsCompact (C R)) ∧
    Tendsto (fun R => canonicalMeasure F G (C R)ᶜ) atTop (𝓝 0) ∧
    let μM := (L J).measure
    let e := (L J).e
    let β := (L J).β
    ∃ (κ : ℝ), 0 < κ ∧
    ∃ (s : Set ℕ) (b : HilbertBasis s ℂ (inducedHilbertSpace K (hK J).isCompact std hs hc p[J] u[J] l[J] μM e β))
      (φ : s → H → ℂ) (E : s → Λ → H → ℂ),
      (∀ j, IsSquareIntegrableInducedForm K (hK J).isCompact std hs hc p[J] u[J] l[J] (φ j) ∧
        ⇑(b j : Lp ℂ 2 (inducedL2Measure K (hK J).isCompact l[J] μM e β)) =ᵐ[inducedL2Measure K (hK J).isCompact l[J] μM e β]
          inducedRestriction K p[J] l[J] (φ j)) ∧
      (∀ j, LeviEigenform p[J] l[J] (φ j)) ∧ EisensteinLineExpansion hG er κ E ∧
      ∀ V : Finset (FinitePlace F),
      let W := {v // v ∉ V}
      ∃ z : s → ℝ → W → Pair, (∀ j w, UnitaryLine (fun t => z j t w)) ∧
        (∀ j (t : ℝ), HasOutsideType V (z j t) ((hK J).parameterTwist (φ j)
          (imaginaryParameter F P[J] (er (fun _ => t)).val))) ∧
        ∀ u : C_c(H, ℂ), IsLeftFiniteTestFunction F G (K.comap (ofInfinite F G).toMonoidHom) u →
          IsAdelicTestFunction F G u → LeftFixedOutside V u →
        ∃ U : List (W × ℕ × ℤ) → C_c(H, ℂ), (∀ l, IsAdelicTestFunction F G (U l)) ∧
          (∀ l, RealizesSectionWord V l u (U l)) ∧ LineWordAction hG hi J er E u U z ∧
        ∀ v : C_c(H, ℂ), IsLeftFiniteTestFunction F G (K.comap (ofInfinite F G).toMonoidHom) v →
          IsAdelicTestFunction F G v →
        ∃ (B B' : s → Λ → H → ℂ)
          (A : ∀ j, StandardExpansion hG hi D J hK std hs hc proj (φ j) u (B j))
          (A' : ∀ j, StandardExpansion hG hi D J hK std hs hc proj (φ j) v (B' j)),
          (∀ j (t : RealCharacterParameter F P[J]) g,
            rightConvolution F G u (E j (imaginaryParameter F _ t)) g = B j (imaginaryParameter F _ t) g) ∧
          (∀ j (t : RealCharacterParameter F P[J]) g,
            rightConvolution F G v (E j (imaginaryParameter F _ t)) g = B' j (imaginaryParameter F _ t) g) ∧
          let x := corootPath (L J).e er
          let W₀ := fun j => weylGram hG hi D J hK std hs hc proj (fun S => (L S).measure) (fun S => (L S).n)
            (fun S => (L S).e) (fun S => (L S).β) Z.c (A j) (A' j) x
          ∃ (σ : ∀ j, Bool ≃ Fin ((A j).size J)) (σ' : ∀ j, Bool ≃ Fin ((A' j).size J)),
            (∀ j b y, realWeylParameter l[J] ((A j).cw J (σ j b)) (proj J) (er y).val = (er (lineAction b y)).val) ∧
            (∀ j b y, realWeylParameter l[J] ((A' j).cw J (σ' j b)) (proj J) (er y).val = (er (lineAction b y)).val) ∧
            (PoleLocal (fun j t => W₀ j (σ j false) (σ' j true) t t) →
             PoleLocal (fun j t => W₀ j (σ j true) (σ' j false) t t) →
             LineAsymptotic atTop id (fun R l =>
              continuousDiagonal (discreteSpectrum F G hG) (canonicalRow hG (U l)) (canonicalRow hG v) (C R) -
              weylAtom z (fun j t => W₀ j (σ j false) (σ' j true) t t)
                ((Z.haarFactor : ℂ) * (4 * π : ℂ) * (κ : ℂ)^2) l))

/-- Existence of common data over any number field. -/
theorem borelAsymptotic : BorelAsymptotic F := by
  obtain ⟨d, hs, hc, ⟨Z⟩, K, hK, hK₀, hρ, proj, er, L, hk, hp, her, hb, h⟩ :=
    exists_borelLeviExactData F
  have hr : IsClosedSubgroup std := by
    change IsClosedImmersion (𝟙 (G).X.left)
    infer_instance
  have hα := simpleRoots_singleton (𝓕) (borelRoot F) (borelRoot_unique F)
  have hY := corootRay_positive D α₀ hα α₀ (by rw [hα]; exact Set.mem_singleton _)
  obtain ⟨hβ, κ, hκ, s, b, φ, E, hφ, he, ha, hE⟩ := hb
  have hL := chartL2 hG hi (𝓕).generic J hK std hs hc proj (L J) hβ (hp J) hk hr
  refine ⟨d, hs, hc, K, hK, hK₀, hρ, proj, er, L, Z, hk, hp, her, hL, h,
    measurableSet_canonicalHeightCutoff hG hi hK₀ hρ α₀ _,
    isCompact_canonicalHeightCutoff hG hi (𝓕).generic D hK₀ hρ α₀ _ hα hY,
    tendsto_canonicalHeightCutoff_compl hG hi (𝓕).generic hK₀ hρ α₀ _ hα hY,
    κ, hκ, s, b, φ, E, hφ, he, hE, fun V => ?_⟩
  obtain ⟨z,hz,ht,hw⟩ := borelLineWords V hK std hs hc proj er φ E hk hr (fun j => (hφ j).1) he ha
  refine ⟨z, hz, ht, fun u hu hu' hf => ?_⟩
  obtain ⟨U, hU, hU', hzU⟩ := hw u hu hu' hf
  refine ⟨U, hU, hU', hzU, fun v hv hv' => ?_⟩
  choose B hA huB using fun j => ha j u hu
  choose B' hA' hvB using fun j => ha j v hv
  let A := fun j => Classical.choice (hA j)
  let A' := fun j => Classical.choice (hA' j)
  refine ⟨B, B', A, A', huB, hvB, ?_⟩
  exact ExactPairings.word_asymptotic hG hi (𝓕).generic D J hK std hs hc proj er hρ hK₀ L Z
    α₀ hα hY h hL (by decide) hr hE hu' hv' A A' huB hvB hU hzU hz

end Langlands.KazhdanPatterson.RankTwoMoments
