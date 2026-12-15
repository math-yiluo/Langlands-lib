import Langlands.Covering.KazhdanPatterson.KPRankTwoCorootPath
import Langlands.Covering.KazhdanPatterson.KPRankTwoCompatibleCutoff
import Langlands.Global.AdelicSiegelSetupExistence
import Langlands.GroupScheme.Rational.GenericMinimalParabolicProof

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
section Family
variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G)

local notation "Idx" => StandardIndex F G fam.i fam.ν
local notation "B" => fam.bot
attribute [local instance] StandardParabolicFamily.isClosedImmersion_p
private local instance (J : Idx) : Mono (CommGroupScheme.groupHom (fam.f J)).hom.hom.left :=
  (fam.standardPresentation J).mono_groupHom_f

variable [Fintype (relativeWeylGroup fam.i)]
  {K : Subgroup (AdelicGroupPoints F G)} (hK : ∀ J, IsIwasawaCompact (fam.p J) K)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hs : SmoothOfRelativeDimension d G.X.hom)
  (hc : AdelicDifferentialCommutator F G hs)

attribute [local instance] StandardParabolicFamily.closedU


/-- Transport the spectral coordinate and reflection to any presentation of the empty index. -/
theorem MinimalCutoffExpansion.atIndex (α : fam.relativeSimpleRoots B)
    (h : MinimalCutoffExpansion fam hK rho hs hc α) (J : Idx) (hJ : J.val = ∅)
    (pr : fam.P J ⟶ fam.M J) (hpr : fam.l J ≫ pr = 𝟙 _) :
    ∃ (a : fam.relativeSimpleRoots J) (er : (Fin 1 → ℝ) ≃ₗ[ℝ] relativeParameterSpace (F := F) (fam.p J)),
      a.val = α.val ∧ (∀ x, realParameterPairing F (fam.P J) (er x).val (fam.relativeCoroot J a) = x 0) ∧
      (∃ (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) (d₀ : fam.M J ⟶ fam.M J),
        IsWeylConjugation (fam.p J) (fam.l J) (fam.p J) (fam.l J) w d₀ ∧
        weylParameter (fam.l J) d₀ pr ≠ weylParameter (fam.l J) (𝟙 _) pr) ∧
      CutoffExpansion (iU := fam.iU J) (fam.standardPresentation J)
        (fam.isSplitTorus_splitComponent J) fam.isSplitTorus_torus fam.connectedReductive (hK J) rho hs hc er := by
  have he : J = B := Subtype.ext hJ
  subst J
  obtain ⟨er, her, hcut⟩ := h
  obtain ⟨d₀, hw, hne⟩ := minimalReflection_parameter fam α hpr
  exact ⟨α, er, rfl, her, ⟨_, d₀, hw, hne⟩, hcut⟩

end Family
open Langlands.Global
  Langlands.Global.ArthurParabolicSpaces Langlands.Global.ArthurTruncation
  Langlands.Aubert.General.RepresentedParabolic

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

variable {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  (J : ArthurTruncation.StandardIndex hG hi ν)
private local instance (fam : StandardParabolicFamily F G) (S : Langlands.Global.StandardIndex F G fam.i fam.ν) :
    Mono (CommGroupScheme.groupHom (fam.f S)).hom.hom.left := (fam.standardPresentation S).mono_groupHom_f
local notation "AI" => ArthurTruncation.StandardIndex hG hi ν
local notation "Fam" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
local notation "idxA" => familyIndex (Fam)
attribute [local instance] StandardParabolicFamily.isClosedImmersion_p StandardParabolicFamily.closedU
local notation "X₁" => (Fin 1 → ℝ)
local notation "P₀" => Standard.parabolicScheme i ν J.roots
local notation "p₀" => Standard.parabolicHom i ν J.roots
variable [Fintype (relativeWeylGroup (StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν).i)]
variable {K : Subgroup (AdelicGroupPoints F G)} (hK : ∀ S : ArthurTruncation.StandardIndex hG hi ν, IsIwasawaCompact (Standard.parabolicHom i ν S.roots) K)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hs : SmoothOfRelativeDimension d G.X.hom)
  (hc : AdelicDifferentialCommutator F G hs)
  (proj : ∀ S : ArthurTruncation.StandardIndex hG hi ν, Standard.parabolicScheme i ν S.roots ⟶ Standard.leviScheme i ν S.roots)

local notation "H" => AdelicGroupPoints F G
local notation "Λ" => ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots)
local notation "S₀" => idxA J
local notation "M₀" => Standard.leviScheme i ν J.roots
local notation "l₀" => Standard.leviToParabolic i ν J.roots
local notation "u₀" => Standard.unipotentToParabolic i ν J.roots
open scoped Classical

/-- The Borel cutoff formula with the same index, coroot coordinate and Weyl parameter
as the standard truncation formula. -/
theorem cutoffAtCoroot (α : (Fam).relativeSimpleRoots (Fam).bot)
    (hα : ∀ a : (Fam).relativeSimpleRoots (Fam).bot, a = α) (hJ : J.roots = ∅)
    (hp : ∀ S : AI, Standard.leviToParabolic i ν S.roots ≫ proj S = 𝟙 _)
    (hk : IsMaximalCompactSubgroup F G K) (hN : 0 < N) (hr : IsClosedSubgroup rho) :
    simpleFinset ν hG hi \ J.val = {α.val} ∧
    ∃ er : X₁ ≃ₗ[ℝ] relativeParameterSpace (F := F) p₀,
      (∀ x, realParameterPairing F P₀ (er x).val (toCharacterDual F i ν J.roots
        (corootVector (Fam).coroots α.val)) = x 0) ∧
      (∃ (w : Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X) (d₀ : M₀ ⟶ M₀),
        IsWeylConjugation p₀ l₀ p₀ l₀ w d₀ ∧ weylParameter l₀ d₀ (proj J) ≠ weylParameter l₀ (𝟙 _) (proj J)) ∧
      CutoffExpansion (iU := (Fam).iU S₀) ((Fam).standardPresentation S₀)
        ((Fam).isSplitTorus_splitComponent S₀) (Fam).isSplitTorus_torus hG (hK J) rho hs hc er := by
  have hKI := familyIwasawa hG hi hν hK
  have hmin := rankOneCutoff (Fam) hKI rho hs hc α hα hN hr hk
  obtain ⟨a, er, ha, he, hw, he'⟩ := MinimalCutoffExpansion.atIndex (Fam) hKI rho hs hc α hmin
    S₀ hJ (proj J) (hp J)
  refine ⟨?_, er, fun x => ?_, hw, he'⟩
  · have hsimp : simpleRelativeRoots i ν = {α.val} := simpleRoots_singleton (Fam) α hα
    have hz : J.val = ∅ := Finset.coe_injective (hJ.trans Finset.coe_empty.symm)
    rw [hz, Finset.sdiff_empty]
    ext z
    rw [mem_simpleFinset, hsimp, Finset.mem_singleton, Set.mem_singleton_iff]
  · rw [← ha]
    exact (corootPairing_eq hG hi hν J a _).trans (he x)

local notation "Y" => CanonicalQuotient F G
local notation "dY" => canonicalMeasure F G
local notation "Disc" => discreteSpectrum F G hG
local notation "ω" => (((Fintype.card Bool : ℝ≥0∞)⁻¹) • spectralMeasure 1)
attribute [local irreducible] inducedHilbertSpace relativeSymmetricFamilySpace

/-- Simultaneous cutoff expansion and scattering for all left-finite convolutions. -/
def HasCutoffScattering (er : X₁ ≃ₗ[ℝ] relativeParameterSpace (F := F) p₀) : Prop :=
  ∃ μM : Measure (AdelicGroupPoints F M₀), μM.IsHaarMeasure ∧
    IsIwasawaCompatibleMeasure K (hK J).isCompact p₀ u₀ l₀ μM ∧
  ∃ (n : ℕ) (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F P₀) (β : (Fin n → ℝ) → ℝ),
    (Continuous β ∧ HasCompactSupport β ∧ (∀ y, 0 ≤ β y) ∧ ∫ y, β y = 1) ∧
  ∃ (κ : ℝ), 0 < κ ∧
  ∃ (s : Set ℕ) (b : HilbertBasis s ℂ (inducedHilbertSpace K (hK J).isCompact rho hs hc p₀ u₀ l₀ μM e β))
    (v : s → H → ℂ) (E : s → Λ → H → ℂ),
    (∀ j, IsSquareIntegrableInducedForm K (hK J).isCompact rho hs hc p₀ u₀ l₀ (v j) ∧
      ⇑(b j : Lp ℂ 2 (inducedL2Measure K (hK J).isCompact l₀ μM e β)) =ᵐ[inducedL2Measure K (hK J).isCompact l₀ μM e β]
        inducedRestriction K p₀ l₀ (v j)) ∧
    (∀ (j : s) (f : C_c(H, ℂ)), IsLeftFiniteTestFunction F G (K.comap (ofInfinite F G).toMonoidHom) f →
      ∃ B : Λ → H → ℂ, Nonempty (StandardExpansion hG hi D J hK rho hs hc proj (v j) f B) ∧
        ∀ t : RealCharacterParameter F P₀, ∀ g,
          rightConvolution F G f (E j (imaginaryParameter F P₀ t)) g = B (imaginaryParameter F P₀ t) g) ∧
    ∀ (f g : C_c(H, ℂ)) (D : Set Y), IsCompact D →
      let q := eisensteinPair er κ E f g
      (∑' j, ∫⁻ z, ‖q j z‖ₑ ∂((dY).restrict D).prod ω) < ⊤ ∧
      (∀ j, Integrable (q j) (((dY).restrict D).prod ω)) ∧
      continuousDiagonal Disc (canonicalRow hG f) (canonicalRow hG g) D = cutoffSeries ((dY).restrict D) ω q

/-- A single countable basis for all compact cutoffs. Each convolved coefficient for a
left-finite test has standard scattering data on the entire imaginary axis. -/
theorem cutoffScattering (hJ : J.roots = ∅)
    (hp : ∀ S : AI, Standard.leviToParabolic i ν S.roots ≫ proj S = 𝟙 _)
    (hk : IsMaximalCompactSubgroup F G K) (hN : 0 < N) (hr : IsClosedSubgroup rho)
    (er : X₁ ≃ₗ[ℝ] relativeParameterSpace (F := F) p₀)
    (he : CutoffExpansion (iU := (Fam).iU S₀) ((Fam).standardPresentation S₀)
      ((Fam).isSplitTorus_splitComponent S₀) (Fam).isSplitTorus_torus hG (hK J) rho hs hc er) :
  HasCutoffScattering hG hi D J hK rho hs hc proj er := by
  unfold HasCutoffScattering
  obtain ⟨μM, hμ, hμ', n, e, β, hβ, κ, hκ, s, b, v, E, hv, hE, hcut⟩ := he
  refine ⟨μM, hμ, hμ', n, e, β, hβ, κ, hκ, s, b, v, E, hv, ?_, hcut⟩
  intro j f hf
  obtain ⟨D₀, hD, hreg, hser⟩ := hE j
  have hmin : IsMinimalParabolicSubgroup p₀ := by
    rw [hJ]
    exact Standard.isMinimalParabolicSubgroup_parabolicHom_of_genericMinimal i ν genericMinimalParabolic hG hi hν
  obtain ⟨B, hB, hright⟩ := exists_convolvedFamily ((Fam).standardPresentation S₀)
    ((Fam).isSplitTorus_splitComponent S₀) (Fam).isSplitTorus_torus hG (hK J) rho hs hc
    ((Fam).isUnipotentRadical S₀) hN hr hk hmin (hv j).1 hD hreg hser hf
  have hsc := standardScattering hG hi hν D J hK rho hs hc proj hp hk hr hB
  exact ⟨B, HasStandardScattering.expansion hG hi hν D J hK rho hs hc proj hsc, hright⟩

end Langlands.KazhdanPatterson.RankTwoMoments
