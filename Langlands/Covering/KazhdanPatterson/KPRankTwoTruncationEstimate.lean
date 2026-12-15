import Langlands.Covering.KazhdanPatterson.KPRankTwoTruncatedContinuity
import Langlands.Global.AdelicTruncatedEisensteinFamilyUniformAsymptoticsProof

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj CompactlySupported
set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Automorphic.GroupSchemeFunctions Langlands.Analysis.Meromorphic
  Langlands.Global.ArthurParabolicSpaces Langlands.Global.ArthurTruncation
  Langlands.Aubert.General.RepresentedParabolic
open Filter Langlands.GroupScheme.RealTorusSpace
open scoped _root_.Topology
variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
variable {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  (J : ArthurTruncation.StandardIndex hG hi ν)
variable {K : Subgroup (AdelicGroupPoints F G)} (hK : ∀ S : ArthurTruncation.StandardIndex hG hi ν, IsIwasawaCompact (Standard.parabolicHom i ν S.roots) K)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hs : SmoothOfRelativeDimension d G.X.hom)
  (hc : AdelicDifferentialCommutator F G hs)
  (proj : ∀ S : ArthurTruncation.StandardIndex hG hi ν, Standard.parabolicScheme i ν S.roots ⟶ Standard.leviScheme i ν S.roots)

local notation "H" => AdelicGroupPoints F G
local notation "Λ" => ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots)
local notation "AI" => ArthurTruncation.StandardIndex hG hi ν
local notation "P[" S "]" => Standard.parabolicScheme i ν (ArthurTruncation.StandardIndex.roots S)
local notation "M[" S "]" => Standard.leviScheme i ν (ArthurTruncation.StandardIndex.roots S)
local notation "p[" S "]" => Standard.parabolicHom i ν (ArthurTruncation.StandardIndex.roots S)
local notation "l[" S "]" => Standard.leviToParabolic i ν (ArthurTruncation.StandardIndex.roots S)
local notation "u[" S "]" => Standard.unipotentToParabolic i ν (ArthurTruncation.StandardIndex.roots S)
open scoped Classical TensorProduct

/-- A choice of the finite expansions in `HasStandardScattering`, retaining both the
inducing vectors and the meromorphic scattering coefficients. -/
structure StandardExpansion (v : H → ℂ) (f : C_c(H, ℂ)) (B : Λ → H → ℂ) where
  m : ℕ
  vec : Fin m → H → ℂ
  b : Fin m → Λ → ℂ
  DE : Set Λ
  hvec : ∀ j, IsSquareIntegrableInducedForm K (hK J).isCompact rho hs hc p[J] u[J] l[J] (vec j)
  hb : ∀ j, IsMeromorphicInCoordinatesOn (b j) univ
  hconv : ∀ lam, (hK J).inducedConvolution lam f v = fun g => ∑ j, b j lam * vec j g
  him : range (imaginaryParameter F _) ⊆ DE
  hE : ∀ g, IsMeromorphicInCoordinatesOn (fun lam => B lam g) DE
  hser : ∃ R : ℝ, ∀ lam, IsStandardRegularParameter (ν := ν) D J.roots R lam → ∀ g,
    B lam g = ∑ j, b j lam * (hK J).eisensteinSeries (vec j) lam g
  size : AI → ℕ
  w : ∀ S : AI, Fin (size S) → (Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X)
  cw : ∀ S : AI, Fin (size S) → (M[S] ⟶ M[J])
  hw : ∀ S t, IsWeylConjugation p[J] l[J] p[S] l[S] (w S t) (cw S t)
  hinj : ∀ S, Function.Injective (fun t => weylParameter l[J] (cw S t) (proj S))
  hsur : ∀ S, ∀ σ ∈ weylParameterSet p[J] l[J] p[S] l[S] (proj S),
    ∃ t, weylParameter l[J] (cw S t) (proj S) = σ
  k : ℕ
  ψ : ∀ S : AI, Fin (size S) → Fin k → H → ℂ
  a : ∀ S : AI, Fin (size S) → Fin k → Λ → ℂ
  DM : Set Λ
  hψ : ∀ S t j, IsSquareIntegrableInducedForm K (hK S).isCompact rho hs hc p[S] u[S] l[S] (ψ S t j)
  him' : range (imaginaryParameter F _) ⊆ DM
  ha : ∀ S t j, IsMeromorphicInCoordinatesOn (a S t j) DM
  hsum : ∀ S t, ∃ R : ℝ, ∀ lam, IsStandardRegularParameter (ν := ν) D J.roots R lam → ∀ g,
    ∑ j, b j lam * (hK J).intertwiningOperator (hK S) u[J] l[J] u[S] (cw S t) (proj S) (w S t)
      (vec j) lam g = ∑ j, a S t j lam * ψ S t j g

theorem HasStandardScattering.expansion {v : H → ℂ} {f : C_c(H, ℂ)} {B : Λ → H → ℂ}
    (h : HasStandardScattering hG hi hν D J hK rho hs hc proj v f B) :
    Nonempty (StandardExpansion hG hi D J hK rho hs hc proj v f B) := by
  obtain ⟨m, u, b, DE, hu, hb, hf, himag, he, hR, n, w, c, hw, hinj, hsur, k, ψ, a, DM, hψ, hDM, ha, hsum⟩ := h
  exact ⟨⟨m, u, b, DE, hu, hb, hf, himag, he, hR, n, w, c, hw, hinj, hsur, k, ψ, a, DM, hψ, hDM, ha, hsum⟩⟩

section Bound
variable (hρ : Function.Bijective (restrictToTorus F i ν ∅))
  (hK₀ : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (μM : ∀ S : ArthurTruncation.StandardIndex hG hi ν, Measure (AdelicGroupPoints F (Standard.leviScheme i ν S.roots))) (n : ArthurTruncation.StandardIndex hG hi ν → ℕ)
  (e : ∀ S : ArthurTruncation.StandardIndex hG hi ν, (Fin (n S) → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (Standard.parabolicScheme i ν S.roots))
  (β : ∀ S : ArthurTruncation.StandardIndex hG hi ν, (Fin (n S) → ℝ) → ℝ)
  {m : ℕ} (c : Fin m → V T) (μ₁ : Measure (normOneSubgroup F G))
  {v v' : AdelicGroupPoints F G → ℂ} {f f' : C_c(AdelicGroupPoints F G, ℂ)} {B B' : ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots) → AdelicGroupPoints F G → ℂ}
  (A : StandardExpansion hG hi D J hK rho hs hc proj v f B)
  (A' : StandardExpansion hG hi D J hK rho hs hc proj v' f' B')
  (x : ℝ → Fin (n J) → ℝ) (Y : V T)

/-- The exponential error estimate on the nonsingular part of each compact square. -/
def TruncationEstimate : Prop :=
  let z := fun t => imaginaryParameter F P[J] (e J (x t))
  let freq := fun (S : AI) (t : Fin (A.size S)) (t' : Fin (A'.size S)) (a b : ℝ) => weylParameter l[J] (A.cw S t) (proj S) (z a) +
    weylParameter l[J] (A'.cw S t') (proj S) (parameterConj F _ (z b))
  let denom := fun (S : AI) (t : Fin (A.size S)) (t' : Fin (A'.size S)) (a b : ℝ) => ∏ α ∈ simpleFinset ν hG hi \ S.1,
    complexParameterPairing F _ (freq S t t' a b) (toCharacterDual F i ν S.roots (corootVector D α))
  let μQ := LeftCosetSpace.discreteQuotientMeasure (rationalNormOneSubgroup F G)
    (isDiscrete_rationalNormOneSubgroup F G) μ₁
  ∀ L : ℝ, ∃ δ C : ℝ, 0 < δ ∧ ∀ᶠ R : ℝ in atTop, ∀ a b, |a| ≤ L → |b| ≤ L →
    (∀ S t t', denom S t t' a b ≠ 0) →
    ‖(∫ q, truncatedPath hG hi D J hρ hK₀ (e J) x Y B R a q *
        (starRingEnd ℂ) (truncatedPath hG hi D J hρ hK₀ (e J) x Y B' R b q) ∂μQ) -
      ∑ S : AI, ∑ t, ∑ t', (corootCovolume hG hi ν D S (e S) c : ℂ) *
        Complex.exp (complexParameterPairing F _ (freq S t t' a b) (toCharacterDual F i ν S.roots (R • Y))) *
        (∑ j, ∑ k, A.a S t j (z a) * (starRingEnd ℂ) (A'.a S t' k (z b)) *
          inducedInnerProduct K (hK S).isCompact p[S] l[S] (μM S) (e S) (β S) (A.ψ S t j) (A'.ψ S t' k)) /
        denom S t t' a b‖ ≤ C * Real.exp (-(δ * R))

end Bound

include hν in
/-- Choose one maximal compact for the ray estimates of all pairs of standard expansions. -/
theorem exists_truncationEstimate :
  ∃ K : Subgroup (AdelicGroupPoints F G),
    IsMaximalCompactSubgroup F G K ∧
    IsIwasawaCompact (Standard.parabolicHom i ν ∅) K ∧
    (∀ S : ArthurTruncation.StandardIndex hG hi ν, IsIwasawaCompact (Standard.parabolicHom i ν S.roots) K) ∧
    (∀ (T₀ : CommGroupScheme (Spec (CommRingCat.of F))) (j : T₀ ⟶ T),
      AdelicSiegelFactors.IsSiegelAlgebraicSetup F G T i ν T₀ j →
        AdelicSiegelFactors.IsPositiveTorusCompatible F G T i ν T₀ j K) ∧
  ∀ (D : RelativeRootReflectionData i) (hρ : Function.Bijective (restrictToTorus F i ν ∅))
    (hK₀ : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
    (hK : ∀ S : ArthurTruncation.StandardIndex hG hi ν, IsIwasawaCompact (Standard.parabolicHom i ν S.roots) K),
  ∀ {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hcalc : AdelicDifferentialCommutator F G hsmooth),
    IsClosedSubgroup rho →
  ∀ (proj : ∀ S : ArthurTruncation.StandardIndex hG hi ν,
      Standard.parabolicScheme i ν S.roots ⟶ Standard.leviScheme i ν S.roots),
    (∀ S : ArthurTruncation.StandardIndex hG hi ν,
      Standard.leviToParabolic i ν S.roots ≫ proj S = 𝟙 (Standard.leviScheme i ν S.roots)) →
  ∀ (μM : ∀ S : ArthurTruncation.StandardIndex hG hi ν,
      Measure (AdelicGroupPoints F (Standard.leviScheme i ν S.roots))),
    (∀ S : ArthurTruncation.StandardIndex hG hi ν, (μM S).IsHaarMeasure ∧
      IsIwasawaCompatibleMeasure K (hK S).isCompact (Standard.parabolicHom i ν S.roots)
        (Standard.unipotentToParabolic i ν S.roots) (Standard.leviToParabolic i ν S.roots)
        (μM S)) →
  ∀ (n : ArthurTruncation.StandardIndex hG hi ν → ℕ)
    (e : ∀ S : ArthurTruncation.StandardIndex hG hi ν, (Fin (n S) → ℝ) ≃ₗ[ℝ]
      RealCharacterParameter F (Standard.parabolicScheme i ν S.roots))
    (β : ∀ S : ArthurTruncation.StandardIndex hG hi ν, (Fin (n S) → ℝ) → ℝ),
    (∀ S : ArthurTruncation.StandardIndex hG hi ν, Continuous (β S) ∧ HasCompactSupport (β S) ∧ ∫ y, β S y = 1) →
  ∀ (m : ℕ) (c : Fin m → V T), LinearIndependent ℝ c →
    Submodule.span ℝ (Set.range c) = relativeCentralDirections i →
  ∀ (μ₁ : Measure (normOneSubgroup F G)), μ₁.IsHaarMeasure →
  ∀ (s : (Fin m → ℝ) → AdelicGroupPoints F G),
    (∀ (y : Fin m → ℝ) (χ : rationalCharacters G),
      characterLog F G (s y) χ =
        pair T (rationalCharacterRestrictReal i ((1 : ℝ) ⊗ₜ[ℤ] χ)) (∑ k, y k • c k)) →
    (∀ f : C_c(AdelicGroupPoints F G, ℂ),
      ∫ g, f g ∂(Measure.haar : Measure (AdelicGroupPoints F G)) =
        ∫ y, ∫ x, f ((x : AdelicGroupPoints F G) * s y) ∂μ₁ ∂(volume : Measure (Fin m → ℝ))) →
  ∀ (J : ArthurTruncation.StandardIndex hG hi ν)
    {v v' : H → ℂ} {f f' : C_c(H, ℂ)} {B B' : ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots) → H → ℂ}
    (A : StandardExpansion hG hi D J hK rho hsmooth hcalc proj v f B)
    (A' : StandardExpansion hG hi D J hK rho hsmooth hcalc proj v' f' B')
    (x : ℝ → Fin (n J) → ℝ) (Y : V T), Continuous x →
    (∀ a b, restrictToTorus F i ν J.roots (e J (x a)) - restrictToTorus F i ν J.roots (e J (x b)) ∈ relativeRootSpanReal i) →
    (∀ α ∈ simpleRelativeRoots i ν, 0 < eval T α Y) →
    TruncationEstimate hG hi D J hK rho hsmooth hcalc proj hρ hK₀ μM n e β c μ₁ A A' x Y := by
  obtain ⟨K, hk, hk₀, hk', hp, h⟩ := localTruncatedEisensteinFamilyUniformAsymptotics F G T i ν hG hi hν
  refine ⟨K, hk, hk₀, hk', hp, ?_⟩
  intro D hρ hK₀ hK N d rho hs hc hr π hπ μM hμM n e β hβ m c hli hspan μ₁ hμ₁ s hs' hhaar
    J v v' f f' B B' A A' x Y hx hroot hY
  unfold TruncationEstimate
  intro z freq denom μQ L
  let I := x '' Icc (-L) L
  have hI : IsCompact I := isCompact_Icc.image hx
  obtain ⟨δ, hδ, C, t₀, hest⟩ := (h D hρ hK₀ hK).1 rho hs hc hr π hπ μM hμM n e β hβ m c hli hspan
    μ₁ hμ₁ s hs' hhaar J A.m A.vec A.b B A.DE A.hvec A.hb A.hE A.hser (fun S => Fin (A.size S))
    A.w A.cw A.hw A.hinj A.hsur A.k A.ψ A.a A.DM A.hψ A.ha A.hsum
    J A'.m A'.vec A'.b B' A'.DE A'.hvec A'.hb A'.hE A'.hser (fun S => Fin (A'.size S))
    A'.w A'.cw A'.hw A'.hinj A'.hsur A'.k A'.ψ A'.a A'.DM A'.hψ A'.ha A'.hsum
    1 (fun _ => Y) (fun _ => hY) (I ×ˢ I) (hI.prod hI) (by
      rintro ⟨_, _⟩ ⟨⟨a, _, rfl⟩, ⟨b, _, rfl⟩⟩
      exact ⟨hroot a b, ⟨A.him ⟨_, rfl⟩, A.him' ⟨_, rfl⟩⟩, A'.him ⟨_, rfl⟩, A'.him' ⟨_, rfl⟩⟩)
  refine ⟨δ, C, hδ, ?_⟩
  filter_upwards [eventually_ge_atTop t₀, eventually_ge_atTop (0 : ℝ)] with R hR hpos
  intro a b ha hb hden
  have Hest := (hest (fun _ => R) (fun _ => hpos) (by simpa using hR) (x a, x b)
    ⟨mem_image_of_mem x (abs_le.mp ha), mem_image_of_mem x (abs_le.mp hb)⟩).2.2 hden
  simp only [Finset.univ_unique, Finset.sum_singleton] at Hest
  exact Hest

end Langlands.KazhdanPatterson.RankTwoMoments
