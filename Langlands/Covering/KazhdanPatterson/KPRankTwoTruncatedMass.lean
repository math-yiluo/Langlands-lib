import Langlands.Covering.KazhdanPatterson.KPRankTwoSpectralDuality
import Langlands.Global.ArthurNormOneFamilyEstimateProof
import Langlands.Global.ArthurTruncationFamilyMeasurability
import Langlands.Global.AdelicFiniteVolumeProof

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Set Filter
open scoped CategoryTheory.MonObj ContDiff ENNReal Pointwise
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option maxRecDepth 4096

namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace Langlands.Global
  Langlands.Global.AdelicGroupPoints Langlands.Global.ArthurParabolicSpaces
  Langlands.Automorphic.GroupSchemeFunctions Langlands.Global.AdelicSiegelFactors
  Langlands.Global.ArthurTruncation Langlands.Global.RepresentationGrowth

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {d e N : ℕ} {hsmooth : SmoothOfRelativeDimension d G.X.hom}
  (atlas : NormOneLieAtlas F G hsmooth e)
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {i : T.toGrp ⟶ G} [Mono i.hom.hom.left]
  {ν : cocharacterLattice T} (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  (hν : IsGenericCocharacter i ν) (D : RelativeRootReflectionData i)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (hρ : Function.Bijective (restrictToTorus F i ν ∅))
  (rho : MatrixRepresentation G (Fin N))

local notation "A" => AdelicGroupPoints F G
local notation "A₁" => normOneSubgroup F G
local notation "Γ" => rationalSubgroup F G
local notation "Γ₁" => rationalNormOneSubgroup F G
local notation "Q₁" => NormOneRationalQuotient F G
local notation "H" => adelicSourceNorm F G rho

variable {Ω : Type} [MeasurableSpace Ω] (m : Measure Ω) (φ : Ω → AdelicGroupPoints F G → ℂ)

/-- A smooth fixed-level spectral family whose differential words have square mass of
polynomial growth of one common degree. -/
def SpectralGrowth : Prop :=
  (∀ o, ∀ δ ∈ Γ, ∀ g, φ o (δ * g) = φ o g) ∧
  Measurable (fun z : Ω × A₁ => φ z.1 z.2) ∧
  (∃ (K₀ : Subgroup (FiniteAdelicGroupPoints F G)) (hc : IsCompact (K₀ : Set (FiniteAdelicGroupPoints F G))),
    IsOpen (K₀ : Set (FiniteAdelicGroupPoints F G)) ∧
    ∀ o, IsNormOneCr atlas ∞ K₀ hc (fun y => φ o y)) ∧
  ∃ n : ℕ, 0 < n ∧ ∀ X : NormOneDifferentialWord e,
    let g := fun (y : A₁) (o : Ω) => ENNReal.ofReal ‖normOneDifferential atlas X (fun z => φ o z) y‖
    (∀ y, Measurable (g y)) ∧ ∃ B : ℝ≥0∞, B ≠ ⊤ ∧ ∀ y : A₁,
      ENNReal.ofReal (H y ^ (-(n : ℝ))) * squareMass m (g y) ≤ B

variable [SigmaFinite m]
local notation "Λ" => normOneTruncation hG hi D hK hρ

include hν in
/-- The spectral square mass after regular truncation is uniformly bounded in the group point. -/
theorem SpectralGrowth.truncated (hN : 0 < N) (hr : IsClosedSubgroup rho)
    (h : SpectralGrowth atlas rho m φ) :
    ∃ c : ℝ, ∀ Tp : V T, (∀ β ∈ simpleRelativeRoots i ν, c < eval T β Tp) →
      Measurable (fun z : Ω × Q₁ => Λ Tp (fun y => φ z.1 y) z.2.out) ∧
      ∃ M : ℝ≥0∞, M ≠ ⊤ ∧ ∀ y : A₁,
        squareMass m (fun o => ENNReal.ofReal ‖Λ Tp (fun z => φ o z) y‖) ≤ M := by
  let : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
  let := atlas.chartedSpace
  obtain ⟨hinv, hm, ⟨K₀, hc, ho, hcr⟩, n, hn, hd⟩ := h
  let ψ := fun (o : Ω) (y : A₁) => φ o y
  obtain ⟨c, hFam⟩ := exists_isNormOneFamilyEstimate.{0, 0} hG hi hν D hK hρ atlas rho hN hr
  refine ⟨c, fun Tp hTp => ⟨measurable_normOneTruncation_family hG hi hν D hK hρ Tp
    (f := ψ) hm (fun o r hr' g => hinv o _ (rationalNormOneSubgroupInclusion F G ⟨r, hr'⟩).property g), ?_⟩⟩
  obtain ⟨C, T₁, hC, hcover⟩ := iwasawaSiegelCovering F G T i ν hG hi hν K hK hρ
  obtain ⟨r, ops, B, -, -, hest⟩ := hFam Tp hTp C hC T₁ 1 n one_pos hn K₀ hc ho
  have hcr' (o) : IsNormOneCr atlas r K₀ hc (ψ o) :=
    ⟨(hcr o).1, (hcr o).2.1, fun g => ((hcr o).2.2 g).of_le (by exact_mod_cast le_top)⟩
  let a := fun y : A₁ => ENNReal.ofReal (H y ^ (-(n : ℝ)))
  let g := fun X (y : A₁) (o : Ω) => ENNReal.ofReal ‖normOneDifferential atlas X (ψ o) y‖
  choose L hL hle using fun X => (hd X).2
  let S := ∑ X ∈ ops, L X
  have hs : S ≠ ⊤ := ENNReal.sum_ne_top.mpr fun X _ => hL X
  have hS (y : A₁) : a y * ∑ X ∈ ops, squareMass m (g X y) ≤ S := by
    rw [Finset.mul_sum]
    exact Finset.sum_le_sum fun X _ => hle X y
  obtain ⟨c₀, hc₀, hc₀le⟩ := exists_pos_le_adelicSourceNorm (F := F) (G := G) rho hN
  let M := (B : ℝ≥0∞) * S / ENNReal.ofReal c₀
  have hM : M ≠ ⊤ := ENNReal.div_ne_top (ENNReal.mul_ne_top ENNReal.coe_ne_top hs)
    (ENNReal.ofReal_pos.mpr hc₀).ne'
  let u := fun (y : A₁) (o : Ω) => ENNReal.ofReal ‖Λ Tp (ψ o) y‖
  have hSiegel (y : A₁) (hy : (y : A) ∈ siegelSet hi hK hρ C (simpleFinset ν hG hi) T₁) :
      squareMass m (u y) ≤ M := by
    have hh := fun μ' : Measure Ω => hest Ω μ' ψ hcr' hm y hy
    refine squareMass_family ops a g (fun X _ => (hd X).1) (f := u y)
      (hh m).1.norm.ennreal_ofReal (fun _ => ENNReal.ofReal_ne_top)
      (ENNReal.ofReal_pos.mpr hc₀).ne' ENNReal.ofReal_ne_top ?_ hS
    intro μ'
    have hmu := (hh μ').2
    simp only [Nat.cast_one, Real.rpow_one] at hmu
    exact le_trans (mul_le_mul' (ENNReal.ofReal_le_ofReal (hc₀le y)) le_rfl) hmu
  refine ⟨M, hM, fun y => ?_⟩
  let Δ := simpleFinset ν hG hi
  have hcov := hcover Δ (Finset.mem_powerset.mpr (subset_refl Δ))
  have hy : (y : A) ∈
      (parabolicRationalImage (Standard.parabolicHom i ν (Δ : Set (characterLattice T))) : Set A) *
        siegelSet hi hK hρ C Δ T₁ := hcov.symm ▸ mem_univ _
  obtain ⟨δ, hδ, z, hz, he⟩ := Set.mem_mul.mp hy
  have hδ' : δ ∈ Γ := by
    obtain ⟨b, -, rfl⟩ := hδ
    exact b.2
  have hz₁ : z ∈ A₁ := ((A₁).mul_mem_cancel_left (rationalSubgroup_le_normOneSubgroup F G hδ')).mp
    (he.symm ▸ y.2)
  suffices hu : u y = u ⟨z, hz₁⟩ by
    change squareMass m (u y) ≤ M
    rw [hu]
    exact hSiegel _ hz
  funext o
  dsimp only [u, ψ]
  rw [normOneTruncation_restrict hG hi D hK hρ hν, normOneTruncation_restrict hG hi D hK hρ hν,
    ← he, Idempotence.truncation_rational_mul hG hi hν D hK hρ Tp (φ o) (hinv o) hδ']

end Langlands.KazhdanPatterson.RankTwoMoments
