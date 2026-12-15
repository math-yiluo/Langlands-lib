import Langlands.Covering.KazhdanPatterson.KPRankTwoTruncationCharts
import Langlands.Covering.KazhdanPatterson.KPRankTwoCutoffScattering
import Langlands.Covering.KazhdanPatterson.KPRankTwoTruncatedDiagonal
import Langlands.Global.ArthurCuspidalRepresentativeBounds

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj CompactlySupported ENNReal NNReal InnerProductSpace ComplexConjugate
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option synthInstance.maxHeartbeats 400000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
  Langlands.Automorphic.GroupSchemeFunctions Langlands.Analysis.Meromorphic
  Langlands.Global.RestrictionSplitCentre Langlands.QuotientIntegration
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
local notation "Y" => CanonicalQuotient F G
local notation "dY" => canonicalMeasure F G
local notation "Disc" => discreteSpectrum F G hG
local notation "ω" => (((Fintype.card Bool : ℝ≥0∞)⁻¹) • spectralMeasure 1)
attribute [local irreducible] inducedHilbertSpace relativeSymmetricFamilySpace
local notation "Fam" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
local notation "X₁" => (Fin 1 → ℝ)
variable (er : (Fin 1 → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) (Standard.parabolicHom i ν J.roots))

/-- A common cutoff basis with scattering for every left-finite test, relative to a
prescribed inducing chart. -/
def ScatteringBasis (C : LeviChart hG hi J hK) : Prop :=
  let μM := C.measure
  let e := C.e
  let β := C.β
  (∀ y, 0 ≤ β y) ∧
  ∃ (κ : ℝ), 0 < κ ∧
  ∃ (s : Set ℕ) (b : HilbertBasis s ℂ (inducedHilbertSpace K (hK J).isCompact rho hs hc p[J] u[J] l[J] μM e β))
    (v : s → H → ℂ) (E : s → Λ → H → ℂ),
    (∀ j, IsSquareIntegrableInducedForm K (hK J).isCompact rho hs hc p[J] u[J] l[J] (v j) ∧
      ⇑(b j : Lp ℂ 2 (inducedL2Measure K (hK J).isCompact l[J] μM e β)) =ᵐ[inducedL2Measure K (hK J).isCompact l[J] μM e β]
        inducedRestriction K p[J] l[J] (v j)) ∧
    (∀ (j : s) (f : C_c(H, ℂ)), IsLeftFiniteTestFunction F G (K.comap (ofInfinite F G).toMonoidHom) f →
      ∃ B : Λ → H → ℂ, Nonempty (StandardExpansion hG hi D J hK rho hs hc proj (v j) f B) ∧
        ∀ t : RealCharacterParameter F P[J], ∀ g,
          rightConvolution F G f (E j (imaginaryParameter F P[J] t)) g = B (imaginaryParameter F P[J] t) g) ∧
    ∀ (f g : C_c(H, ℂ)) (D : Set Y), IsCompact D →
      let q := eisensteinPair er κ E f g
      (∑' j, ∫⁻ z, ‖q j z‖ₑ ∂((dY).restrict D).prod ω) < ⊤ ∧
      (∀ j, Integrable (q j) (((dY).restrict D).prod ω)) ∧
      continuousDiagonal Disc (canonicalRow hG f) (canonicalRow hG g) D = cutoffSeries ((dY).restrict D) ω q

/-- Compact-interval Maass–Selberg expansion for all pairs of scattering families,
with one choice of the charts at all standard targets. -/
def CompactPairings (hρ : Function.Bijective (restrictToTorus F i ν ∅))
    (hK₀ : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
    (L : ∀ S : AI, LeviChart hG hi S hK) (α : characterLattice T) : Prop :=
  ∀ (Z : CentreChart (F := F) (i := i)) {v v' : H → ℂ} {f f' : C_c(H, ℂ)} {B B' : Λ → H → ℂ}
    (A : StandardExpansion hG hi D J hK rho hs hc proj v f B)
    (A' : StandardExpansion hG hi D J hK rho hs hc proj v' f' B'),
    let x := corootPath (L J).e er
    let W := weylGram hG hi D J hK rho hs hc proj (fun S => (L S).measure) (fun S => (L S).n)
      (fun S => (L S).e) (fun S => (L S).β) Z.c A A' x
    let P₀ := truncatedGram hG hi D J hρ hK₀ (fun S => (L S).n) (fun S => (L S).e) Z.measure x (corootVector D α) B B'
    ∃ (σ : Bool ≃ Fin (A.size J)) (σ' : Bool ≃ Fin (A'.size J)),
      (∀ b y, realWeylParameter l[J] (A.cw J (σ b)) (proj J) (er y).val = (er (lineAction b y)).val) ∧
      (∀ b y, realWeylParameter l[J] (A'.cw J (σ' b)) (proj J) (er y).val = (er (lineAction b y)).val) ∧
      CompactDiagonal P₀ (W (σ false) (σ' false)) (W (σ true) (σ' true))
        (W (σ false) (σ' true)) (W (σ true) (σ' false))

/-- One maximal compact, Levi normalization and parameter chart for both the cutoff
spectral expansion and the truncated pairings. -/
def RankOneCutoffData (α : characterLattice T) : Prop :=
  ∃ (K : Subgroup H) (hK : ∀ S : AI, IsIwasawaCompact p[S] K)
    (hK₀ : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
    (hρ : Function.Bijective (restrictToTorus F i ν ∅)) (proj : ∀ S : AI, P[S] ⟶ M[S])
    (er : X₁ ≃ₗ[ℝ] relativeParameterSpace (F := F) p[J]) (L : ∀ S : AI, LeviChart hG hi S hK),
    IsMaximalCompactSubgroup F G K ∧ (∀ S : AI, l[S] ≫ proj S = 𝟙 _) ∧
    (∀ y, realParameterPairing F P[J] (er y).val (toCharacterDual F i ν J.roots (corootVector D α)) = y 0) ∧
    ScatteringBasis hG hi D J hK rho hs hc proj er (L J) ∧
    CompactPairings hG hi D J hK rho hs hc proj er hρ hK₀ L α

/-- Existence of joint cutoff and truncation data in relative rank one. -/
theorem rankOneCutoffData (α : (Fam).relativeSimpleRoots (Fam).bot)
    (hα : ∀ a : (Fam).relativeSimpleRoots (Fam).bot, a = α) (hJ : J.roots = ∅)
    (hN : 0 < N) (hr : IsClosedSubgroup rho) :
    RankOneCutoffData hG hi (Fam).coroots J rho hs hc α.val := by
  let : Fintype (relativeWeylGroup (Fam).i) := @Fintype.ofFinite _ (hG.finite_relativeWeylGroup i hi)
  obtain ⟨K, hk, hk₀, hk', hpos, hbound⟩ := exists_truncationEstimate hG hi hν
  have hρ := bijective_restrictToTorus_minimal F G T i ν hG hi hν
  obtain ⟨pr, hp⟩ := exists_leviProjections hG hi hν
  obtain ⟨hΔ, er, her, ⟨w, d₀, hw, hne⟩, he⟩ := cutoffAtCoroot hG hi hν J hk' rho hs hc pr α hα hJ hp hk hN hr
  let D := (Fam).coroots
  obtain ⟨μM, hμ, hμ', n, e, β, hβ, κ, hκ, s, b, v, E, hv, hex, hcut⟩ :=
    cutoffScattering hG hi hν D J hk' rho hs hc pr hJ hp hk hN hr er he
  let C : LeviChart hG hi J hk' := ⟨μM, hμ, hμ', n, e, β, hβ.1, hβ.2.1, hβ.2.2.2⟩
  obtain ⟨L, hL⟩ := extend_leviChart hG hi hν J hk' hk C
  refine ⟨K, hk', hk₀, hρ, pr, er, L, hk, hp, her, ?_, ?_⟩
  · rw [hL]
    exact ⟨hβ.2.2.1, κ, hκ, s, b, v, E, hv, hex, hcut⟩
  · intro Z v v' f f' B B' A A'
    let x := corootPath (L J).e er
    have hY := corootRay_positive D α.val (simpleRoots_singleton (Fam) α hα)
    have ht := hbound D hρ hk₀ hk' rho hs hc hr pr hp (fun S => (L S).measure)
      (fun S => ⟨(L S).haar, (L S).compat⟩) (fun S => (L S).n) (fun S => (L S).e)
      (fun S => (L S).β) (fun S => (L S).weight) Z.m Z.c Z.independent Z.span Z.measure Z.haar
      Z.s Z.log Z.disintegrate J A A' x (corootVector D α.val) x.continuous_of_finiteDimensional
      (corootPath_sub_mem hG hi hν J (L J).e er) hY
    exact TruncationEstimate.diagonal hG hi hν D J hk' rho hs hc pr hρ hk₀ (fun S => (L S).measure)
      (fun S => (L S).n) (fun S => (L S).e) (fun S => (L S).β) Z.c Z.measure A A' x α.val hJ hΔ hp er her
      (corootPath_apply (L J).e er) hw hne hk hpos hr Z.haar hY ht

end Langlands.KazhdanPatterson.RankTwoMoments
