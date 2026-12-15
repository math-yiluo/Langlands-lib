import Langlands.Covering.KazhdanPatterson.KPRankTwoEisensteinFiniteSpan
import Langlands.Global.AdelicWavePacketStandardIntertwining
import Langlands.Global.LocalWavePacketMainTermLimitProof
import Langlands.Global.LocalWavePacketStandardRegularity
import Langlands.Global.AdelicStandardFamilyPresentation
import Langlands.Global.AdelicEisensteinFamilyStandardSource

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

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

section Index
variable
  (fam : StandardParabolicFamily F G)
local notation "Idx" => Langlands.Global.StandardIndex F G fam.i fam.ν
local notation "AI" => ArthurTruncation.StandardIndex fam.connectedReductive fam.maximalSplit fam.ν

/-- Read an Arthur index as the corresponding set of roots in the standard family. -/
abbrev familyIndex (J : AI) : Idx :=
  ⟨J.roots, fun _ h => (mem_simpleFinset fam.connectedReductive fam.maximalSplit).mp
    ((Finset.mem_powerset.mp J.property) h)⟩


end Index
private local instance (fam : StandardParabolicFamily F G) (J : Langlands.Global.StandardIndex F G fam.i fam.ν) :
    Mono (CommGroupScheme.groupHom (fam.f J)).hom.hom.left := (fam.standardPresentation J).mono_groupHom_f

variable {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  (J : ArthurTruncation.StandardIndex hG hi ν)
  [Fintype (relativeWeylGroup (StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν).i)]

local notation "AI" => ArthurTruncation.StandardIndex hG hi ν
local notation "Fam" => StandardParabolicFamily.ofMaximalSplitTorus hG i hi ν hν
local notation "idxA" => familyIndex (Fam)
attribute [local instance] StandardParabolicFamily.isClosedImmersion_p StandardParabolicFamily.closedU

/-- Transfer a threshold for the family presentation to the coroot inequalities of truncation. -/
theorem standardThreshold (R : ℝ) :
    ∃ R' : ℝ, ∀ lam, IsStandardRegularParameter (ν := ν) D J.roots R' lam →
      ((Fam).standardPresentation (idxA J)).IsRegularParameter
        ((Fam).isSplitTorus_splitComponent (idxA J)) (Fam).isSplitTorus_torus R lam := by
  have ht : torusToParabolic F i ν J.roots = (Fam).torus (idxA J) ≫ (Fam).l (idxA J) := by
    apply (Standard.isRepresentedBy_parabolicHom i ν J.roots).hom_ext
    exact (torusToParabolic_comp F i ν J.roots).trans
      ((Category.assoc ((Fam).torus (idxA J)) ((Fam).l (idxA J)) ((Fam).p (idxA J))).trans ((Fam).torus_comp (idxA J))).symm
  have hres : restrictToTorus F i ν J.roots = (Fam).torusRestrictReal (idxA J) := by
    unfold restrictToTorus StandardParabolicFamily.torusRestrictReal
    rw [ht]
  obtain ⟨R', hR⟩ := (Fam).exists_isRegularParameter_of_coroot_lt D (idxA J)
    ((Fam).isSplitTorus_splitComponent (idxA J)) (Fam).isSplitTorus_torus R
  exact ⟨R', fun lam hlam => hR lam fun α hα hαJ => by rw [← hres]; exact hlam α hα hαJ⟩

variable {K : Subgroup (AdelicGroupPoints F G)} (hK : ∀ S : ArthurTruncation.StandardIndex hG hi ν, IsIwasawaCompact (Standard.parabolicHom i ν S.roots) K)
  {N d : ℕ} (rho : MatrixRepresentation G (Fin N)) (hs : SmoothOfRelativeDimension d G.X.hom)
  (hc : AdelicDifferentialCommutator F G hs)
  (proj : ∀ S : ArthurTruncation.StandardIndex hG hi ν, Standard.parabolicScheme i ν S.roots ⟶ Standard.leviScheme i ν S.roots)

local notation "H" => AdelicGroupPoints F G
local notation "Λ" => ComplexCharacterParameter F (Standard.parabolicScheme i ν J.roots)

/-- Finite inducing and scattering data with a common domain for all Weyl terms. -/
def HasStandardScattering (v : H → ℂ) (f : C_c(H, ℂ)) (B : Λ → H → ℂ) : Prop :=
  ∃ (m : ℕ) (u : Fin m → H → ℂ) (b : Fin m → Λ → ℂ) (DE : Set Λ),
    (∀ i, (IsSquareIntegrableInducedForm K (hK J).isCompact rho hs hc ((Fam).p (idxA J)) ((Fam).iU (idxA J)) ((Fam).l (idxA J))) (u i)) ∧ (∀ i, IsMeromorphicInCoordinatesOn (b i) univ) ∧
    (∀ lam, (hK J).inducedConvolution lam f v = fun g => ∑ i, b i lam * u i g) ∧
    range (imaginaryParameter F _) ⊆ DE ∧
    (∀ g, IsMeromorphicInCoordinatesOn (fun lam => B lam g) DE) ∧
    (∃ R : ℝ, ∀ lam, IsStandardRegularParameter (ν := ν) D J.roots R lam → ∀ g,
      B lam g = ∑ i, b i lam * (hK J).eisensteinSeries (u i) lam g) ∧
  ∃ (n : AI → ℕ) (w : ∀ S : AI, Fin (n S) → (Over.mk (𝟙 (Spec (CommRingCat.of F))) ⟶ G.X))
    (c : ∀ S : AI, Fin (n S) → ((Fam).M (idxA S) ⟶ (Fam).M (idxA J))),
    (∀ S t, IsWeylConjugation ((Fam).p (idxA J)) ((Fam).l (idxA J)) ((Fam).p (idxA S)) ((Fam).l (idxA S)) (w S t) (c S t)) ∧
    (∀ S, Function.Injective (fun t => weylParameter ((Fam).l (idxA J)) (c S t) (proj S))) ∧
    (∀ S, ∀ σ ∈ weylParameterSet ((Fam).p (idxA J)) ((Fam).l (idxA J)) ((Fam).p (idxA S)) ((Fam).l (idxA S)) (proj S),
      ∃ t, weylParameter ((Fam).l (idxA J)) (c S t) (proj S) = σ) ∧
  ∃ (k : ℕ) (ψ : ∀ S : AI, Fin (n S) → Fin k → H → ℂ) (a : ∀ S : AI, Fin (n S) → Fin k → Λ → ℂ) (DM : Set Λ),
    (∀ S t j, (IsSquareIntegrableInducedForm K (hK S).isCompact rho hs hc ((Fam).p (idxA S)) ((Fam).iU (idxA S)) ((Fam).l (idxA S))) (ψ S t j)) ∧ range (imaginaryParameter F _) ⊆ DM ∧
    (∀ S t j, IsMeromorphicInCoordinatesOn (a S t j) DM) ∧
    ∀ S t, ∃ R : ℝ, ∀ lam, IsStandardRegularParameter (ν := ν) D J.roots R lam → ∀ g,
      ∑ j₀, b j₀ lam * (hK J).intertwiningOperator (hK S) (Standard.unipotentToParabolic i ν J.roots) (Standard.leviToParabolic i ν J.roots) (Standard.unipotentToParabolic i ν S.roots)
        (c S t) (proj S) (w S t) (u j₀) lam g = ∑ j, a S t j lam * ψ S t j g

/-- A convolved family admits simultaneous finite scattering expansions at every standard target. -/
theorem standardScattering (hp : ∀ S : AI, (Fam).l (idxA S) ≫ proj S = 𝟙 _)
    (hk : IsMaximalCompactSubgroup F G K) (hr : IsClosedSubgroup rho)
    {v : H → ℂ} {f : C_c(H, ℂ)} {B : Λ → H → ℂ}
    (h : IsConvolvedFamily (iU := (Fam).iU (idxA J)) ((Fam).standardPresentation (idxA J))
      ((Fam).isSplitTorus_splitComponent (idxA J)) (Fam).isSplitTorus_torus (hK J) rho hs hc v f B) :
    HasStandardScattering hG hi hν D J hK rho hs hc proj v f B := by
  obtain ⟨m, u, b, DE, hu, hb, hf, himag, he, R, hR⟩ := h
  obtain ⟨R', hR'⟩ := standardThreshold hG hi hν D J R
  refine ⟨m, u, b, DE, hu, hb, hf, himag, he, ⟨R', fun lam hl => hR lam (hR' lam hl)⟩, ?_⟩
  obtain ⟨n, w, c, hw, hinj, hsur, k, ψ, a, DM, hψ, hDM, ha, hsum⟩ :=
    exists_allStandardWeightedIntertwiningExpansions hG hi
      intertwiningSquareIntegrableExpansion D J (fun S => (Fam).A (idxA S)) (fun S => (Fam).a (idxA S))
      (fun S => (Fam).standardPresentation (idxA S)) ((Fam).isSplitTorus_splitComponent (idxA J))
      (Fam).isSplitTorus_torus (standardThreshold hG hi hν D J) (fun S => (Fam).isUnipotentRadical (idxA S))
      (fun S => (Fam).isIso_subgroupMultiplication_levi_radical (idxA S)) proj hp hK hk rho hs hc hr
      (fun _ : Fin 1 => u) (fun _ => b) (fun _ => hu) (fun _ => hb)
  exact ⟨n, w, c, hw, hinj, hsur, k, fun S t => ψ S t 0, fun S t => a S t 0, DM,
    fun S t => hψ S t 0, hDM, fun S t => ha S t 0, fun S t => hsum S t 0⟩

end Langlands.KazhdanPatterson.RankTwoMoments
