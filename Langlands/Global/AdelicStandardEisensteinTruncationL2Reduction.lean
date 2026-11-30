import Langlands.Global.AdelicStandardEisensteinCombinationGrowth
import Langlands.Global.AdelicNormOneUniformGrowthFamily
import Langlands.Global.ArthurTruncationUniformFamilyL2Bound
import Langlands.Global.ArthurTruncationFamilyMeasurability
import Langlands.Global.ArthurNormOneFamilyEstimateProof
import Langlands.Global.ArthurTruncationSelfAdjointProof
import Langlands.Automorphic.GroupSchemePositiveMatrixEmbedding
import Langlands.Automorphic.GroupSchemeNormOneAtlas
import Langlands.Global.InfiniteAdelicTangentComplexification

/-! # Locally uniform square integrability from Fréchet Eisenstein continuation -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj ContDiff

set_option autoImplicit false

namespace Langlands.Global

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace
  Langlands.Automorphic.GroupSchemeFunctions AdelicGroupPoints Langlands.Analysis.Meromorphic
  ArthurTruncation ArthurParabolicSpaces

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (D : RelativeRootReflectionData i)
  {K : Subgroup (AdelicGroupPoints F G)}
  (hK₀ : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))
  (J : ArthurTruncation.StandardIndex hG hi ν)
  (hKP : IsIwasawaCompact (Standard.parabolicHom i ν J.roots) K)

local notation "Pstd" => Standard.parabolicScheme i ν J.roots
local notation "pstd" => Standard.parabolicHom i ν J.roots
local notation "lstd" => Standard.leviToParabolic i ν J.roots
local notation "Ustd" => Standard.unipotentToParabolic i ν J.roots
local notation "Λ" => ComplexCharacterParameter F Pstd
local notation "A" => AdelicGroupPoints F G
local notation "A₁" => normOneSubgroup F G
local notation "Q₁" => NormOneRationalQuotient F G

/-- Fréchet-valued Eisenstein continuation implies the measurable, locally uniformly
square-integrable family conclusion on the actual norm-one rational quotient. -/
def NormOneTruncationStandardEisensteinFamilyL2OfContinuationStatement : Prop :=
  IsGenericCocharacter i ν →
  EisensteinMeromorphicContinuationStatement.{0} → IsMaximalCompactSubgroup F G K →
  ∀ {N d : ℕ} (rho : MatrixRepresentation G (Fin N))
    (hsmooth : SmoothOfRelativeDimension d G.X.hom)
    (hcalc : AdelicDifferentialCommutator F G hsmooth),
    IsClosedSubgroup rho →
  ∀ (μ₁ : Measure A₁), μ₁.IsHaarMeasure →
  ∀ (q : ℕ) (v : Fin q → A → ℂ) (b : Fin q → Λ → ℂ) (E : Λ → A → ℂ) (DE : Set Λ),
    (∀ l, IsSquareIntegrableInducedForm K hKP.isCompact rho hsmooth hcalc pstd Ustd lstd (v l)) →
    (∀ l, IsMeromorphicInCoordinatesOn (b l) univ) →
    (∀ g, IsMeromorphicInCoordinatesOn (fun lam => E lam g) DE) →
    (∃ R : ℝ, ∀ lam, IsStandardRegularParameter D J.roots R lam → ∀ g,
      E lam g = ∑ l, b l lam * hKP.eisensteinSeries (v l) lam g) →
  ∀ (n : ℕ) (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F Pstd)
    (C : Set (Fin n → ℝ)), IsCompact C →
    (∀ x ∈ C, imaginaryParameter F Pstd (e x) ∈ DE) →
  let μQ : Measure Q₁ := LeftCosetSpace.discreteQuotientMeasure (rationalNormOneSubgroup F G)
    (isDiscrete_rationalNormOneSubgroup F G) μ₁
  let ΛE (Tp : V T) (x : Fin n → ℝ) (q : Q₁) : ℂ :=
    normOneTruncation hG hi D hK₀ hρ Tp (fun g => E (imaginaryParameter F Pstd (e x)) g) q.out
  ∃ c₀ : ℝ, ∀ Tp : V T, (∀ β ∈ simpleRelativeRoots i ν, c₀ < eval T β Tp) →
    AEStronglyMeasurable (fun z : (Fin n → ℝ) × Q₁ => ΛE Tp z.1 z.2)
      ((volume.restrict C).prod μQ) ∧
    ∃ B : ℝ, ∀ x ∈ C, MemLp (ΛE Tp x) 2 μQ ∧ ∫ q, ‖ΛE Tp x q‖ ^ 2 ∂μQ ≤ B

set_option maxHeartbeats 900000 in
/-- Apply the compact Fréchet lift and the family estimate to the same supplied compact subgroup. -/
theorem normOneTruncationStandardEisensteinFamilyL2OfContinuation :
    NormOneTruncationStandardEisensteinFamilyL2OfContinuationStatement hG hi D hK₀ hρ J hKP := by
  classical
  intro hν hCont hKmax N d rho hsmooth hcalc hrho μ₁ hμ₁ q v b E DE hv hb hE hreg n e C hC hCE
  let : IsAffine G.X.left := hG.affineScheme
  obtain ⟨N', rho', hN', hrho', htransfer⟩ :=
    exists_positiveMatrixEmbedding_of_isClosedSubgroup rho hrho hsmooth hcalc
  have hd : d = hG.smoothDimension := (Lie.dimension_eq_of_smoothOfRelativeDimension G hsmooth).symm.trans
    (Lie.dimension_eq_of_smoothOfRelativeDimension G hG.smoothDimension_spec)
  subst d
  let atlas := normOneLieAtlas F G hG
  have hJ : J.roots ⊆ simpleRelativeRoots i ν := fun _ h =>
    (mem_simpleFinset hG hi).mp (Finset.mem_powerset.mp J.property h)
  obtain ⟨R, L, hL, w, hcw, hw⟩ := exists_compactGrowthLift_standardEisensteinFamily hG hi hν D
    hJ hKP rho' hsmooth hcalc hN' hrho' hCont hKmax v b E DE
    (fun j => (htransfer _ _ _).mp (hv j).1) hb hE hreg e hC hCE
  let : CompactSpace C := isCompact_iff_compactSpace.mp hC
  obtain ⟨⟨K₀, hK₀c, hK₀o, hcr⟩, p, hp, hder⟩ := compactGrowthFamilyNormOne
    atlas hcalc rho' hN' hrho' R L (range w) hL (isCompact_range hcw)
  let Φ (x : Fin n → ℝ) (g : A₁) := E (imaginaryParameter F Pstd (e x)) g
  have hsmoothΦ (x : C) : IsNormOneCr atlas ∞ K₀ hK₀c (Φ x) := by
    simpa only [Φ, hw x] using hcr (w x) (mem_range_self x)
  have hderΦ (D₀ : NormOneDifferentialWord (normOneLieDim F G hG)) : ∃ B : ℝ, 0 ≤ B ∧
      ∀ x : C, ∀ g : A₁, ‖normOneDifferential atlas D₀ (Φ x) g‖ ≤
        B * RepresentationGrowth.adelicSourceNorm F G rho' g ^ p := by
    obtain ⟨B, hB, hB'⟩ := hder D₀
    exact ⟨B, hB, fun x g => by simpa only [Φ, hw x] using hB' (w x) (mem_range_self x) g⟩
  have hjoint : Continuous (fun z : C × A₁ => Φ z.1 z.2) := by
    have heval := UniformGrowthFrechetSpace.continuous_uncurry_toFun F G rho' hsmooth hcalc hN' hrho' R L
    have hgroup : Continuous (fun z : C × A₁ => (z.2 : A)) := continuous_subtype_val.comp continuous_snd
    have hcomp := heval.comp ((hcw.comp continuous_fst).prodMk hgroup)
    simpa only [Function.comp_def, hw, Φ] using hcomp
  obtain ⟨c₁, hc₁⟩ := exists_isNormOneFamilyEstimate.{0, 0} hG hi hν D hK₀ hρ atlas rho' hN' hrho'
  obtain ⟨c₂, hc₂⟩ := truncationSelfAdjoint F G T i ν hG hi hν D K hK₀ hρ
  refine ⟨max c₁ c₂, fun Tp hTp => ⟨?_, ?_⟩⟩
  · refine aestronglyMeasurable_normOneTruncation_on_compact hG hi hν D hK₀ hρ Tp hC μ₁ hμ₁ Φ
      hjoint.measurable fun x hx δ hδ g => ?_
    exact (hsmoothΦ ⟨x, hx⟩).1 ⟨δ, hδ⟩ g
  · obtain ⟨B, hB⟩ := normOneTruncationFamilyUniformL2Bound atlas hG hi hν D hK₀ hρ rho' Tp
      (fun x : C => Φ x) μ₁ hN' hμ₁
      (hc₁ Tp fun β hβ => (le_max_left c₁ c₂).trans_lt (hTp β hβ))
      (fun f hf => ((hc₂ Tp fun β hβ => (le_max_right c₁ c₂).trans_lt (hTp β hβ)).1 f hf).1)
      ⟨K₀, hK₀c, hK₀o, hsmoothΦ⟩ ⟨p, hp, hderΦ⟩
    exact ⟨B, fun x hx => hB ⟨x, hx⟩⟩

end Langlands.Global
