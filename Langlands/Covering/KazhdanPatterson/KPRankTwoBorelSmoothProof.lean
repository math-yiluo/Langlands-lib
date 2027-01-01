import Langlands.Covering.KazhdanPatterson.KPRankTwoBorelSmoothStatement
import Langlands.Covering.KazhdanPatterson.KPRankTwoBorelFiniteApprox
import Langlands.Covering.KazhdanPatterson.KPRankTwoBorelSmoothAction
import Langlands.Covering.KazhdanPatterson.KPRankTwoWeylClosureProof
import Langlands.Covering.KazhdanPatterson.KPRankTwoWeylDifferenceProof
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

private theorem trivial_leftFinite {u : C_c(H, ℂ)} (hu : IsAdelicTestFunction F G u) :
    IsLeftFiniteTestFunction F G ⊥ u := by
  refine ⟨u.continuous, hu.2.1, FiniteDimensional.span_of_finite ℂ ?_, hu.2.2⟩
  refine (Set.finite_singleton (⇑u)).subset ?_
  rintro _ ⟨k,rfl⟩
  have hk : k.val = 1 := k.property
  exact Set.mem_singleton_iff.mpr (by simp only [hk, map_one, one_mul])

private theorem borelSmooth : BorelSmooth F := by
  obtain ⟨d, hs, hc, ⟨Z⟩, K, hK, hK₀, hρ, proj, er, L, hk, hp, _, hb, h⟩ :=
    exists_borelLeviExactData F
  have hr : IsClosedSubgroup std := by
    change IsClosedImmersion (𝟙 (G).X.left)
    infer_instance
  have hα := simpleRoots_singleton (𝓕) (borelRoot F) (borelRoot_unique F)
  have hY := corootRay_positive D α₀ hα α₀ (by rw [hα]; exact Set.mem_singleton _)
  obtain ⟨hβ, κ, _, s, b, φ, E, hφ, he, ha, hE⟩ := hb
  have hL := chartL2 hG hi (𝓕).generic J hK std hs hc proj (L J) hβ (hp J) hk hr
  have hne (j) : φ j ≠ 0 := by
    intro heq
    apply b.orthonormal.ne_zero j
    apply Subtype.ext
    apply Lp.ext
    refine (hφ j).2.trans ?_
    rw [heq]
    exact (Lp.coeFn_zero ℂ 2 _).symm
  refine ⟨K,hK₀,hρ,hk,measurableSet_canonicalHeightCutoff hG hi hK₀ hρ α₀ _,
    isCompact_canonicalHeightCutoff hG hi (𝓕).generic D hK₀ hρ α₀ _ hα hY,
    tendsto_canonicalHeightCutoff_compl hG hi (𝓕).generic hK₀ hρ α₀ _ hα hY, ?_⟩
  intro V W u hu hfix
  obtain ⟨z,hz,ht,_⟩ := borelLineWords V hK std hs hc proj er φ E hk hr (fun j => (hφ j).1) he ha
  choose U _ hU hw using exists_sectionWordTest V ⊥ (trivial_leftFinite F hu) hu
  have hact : LineWordAction hG hi J er E u U z := by
    refine LineWordAction.of_smooth_induced hG hi (𝓕).generic D J hK std hs hc proj er hk hr hK₀ hρ
      ha (fun j => (hφ j).1.1.2.1.1) (fun j x => hE.1.2.1 (j,x)) hu hU ?_
    intro l j t y
    exact (hw l).induced V (hK J) _ hfix (hφ j).1.1.2.1.1 (ht j t) y
  refine ⟨U,hU,hw,?_⟩
  intro v hv w T
  obtain ⟨r,R₀,hfin⟩ := borelFiniteApprox hK hs hc proj er hρ hK₀ L Z hk (hp J) hL h
    (fun j => (hφ j).1) hne he ha hE V w ht hu hv
  let B := fun (f : C_c(H, ℂ)) j x => rightConvolution F G f (E j x)
  let P := lineGram hG hi D J hK er hρ hK₀ L Z (corootVector D α₀) (B u) (B v)
  let m := (Z.haarFactor : ℂ) * (4 * π : ℂ) * (κ : ℂ) ^ 2
  have hweyl : KPWeylLineExpansion w T := by
    refine kpRankTwoWeylClosure W s w z r R₀ m P T hz hfin ?_ ?_
    · exact (lineGram_truncation hG hi (𝓕).generic D J hK er hρ hK₀ L Z (corootVector D α₀)
        E (B u) (B v) u v (fun _ _ _ => rfl) (fun _ _ _ => rfl) α₀ hα hY hE (by decide) hr hu hv).1
    · exact lineGram_word hG hi (𝓕).generic D J hK std er hρ hK₀ L Z α₀ hα (corootVector D α₀) hY hE
        (by decide) hr (B := B u) (B' := B v) (fun _ _ _ => rfl) (fun _ _ _ => rfl) hU hv hact
  exact ⟨hweyl, (kpRankTwoWeylDifference W w T hweyl).1⟩

/-- A common ordinary cutoff with the Weyl expansion and squared discriminant
asymptotic for smooth adelic tests. -/
theorem kpRankTwoBorelSmooth : KPRankTwoBorelSmoothStatement := fun _ _ _ => borelSmooth _

end Langlands.KazhdanPatterson.RankTwoMoments
