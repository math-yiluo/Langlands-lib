import Langlands.Covering.KazhdanPatterson.KPRankTwoStandardScattering
import Langlands.Global.AdelicTruncatedEisensteinFamilyL2ContinuityProof
import Langlands.Analysis.PolynomialExponentialCoordinateLimit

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

/-- Square integrability and continuity in the spectral parameter on a fixed interval. -/
def IntervalL2 {Q : Type*} [MeasurableSpace Q] (μq : Measure Q) (L : ℝ) (u : ℝ → Q → ℂ) : Prop :=
  ∀ x ∈ Icc (-L) L, MemLp (u x) 2 μq ∧
    Tendsto (fun y => eLpNorm (fun q => u y q - u x q) 2 μq) (𝓝[Icc (-L) L] x) (𝓝 0)

/-- Continuity of the pairing on the square, including both singular lines. -/
theorem IntervalL2.pairing {Q : Type*} [MeasurableSpace Q] {μq : Measure Q} {L : ℝ}
    {u v : ℝ → Q → ℂ} (hu : IntervalL2 μq L u) (hv : IntervalL2 μq L v) :
    ContinuousOn (fun p : ℝ × ℝ => ∫ q, u p.1 q * (starRingEnd ℂ) (v p.2 q) ∂μq)
      (Icc (-L) L ×ˢ Icc (-L) L) := by
  rw [continuousOn_iff_continuous_domRestrict, continuous_iff_seqContinuous]
  intro z p hz
  have h := (continuous_subtype_val.tendsto p).comp hz
  have h₁ : Tendsto (fun n => (z n).val.1) atTop (𝓝[Icc (-L) L] p.val.1) :=
    tendsto_nhdsWithin_iff.mpr ⟨(continuous_fst.tendsto _).comp h, Eventually.of_forall fun n => (z n).property.1⟩
  have h₂ : Tendsto (fun n => (z n).val.2) atTop (𝓝[Icc (-L) L] p.val.2) :=
    tendsto_nhdsWithin_iff.mpr ⟨(continuous_snd.tendsto _).comp h, Eventually.of_forall fun n => (z n).property.2⟩
  exact Langlands.Analysis.tendsto_integral_mul_conj_of_eLpNorm
    (u := fun n => u (z n).val.1) (v := fun n => v (z n).val.2)
    (u₀ := u p.val.1) (v₀ := v p.val.2)
    (fun n => (hu _ (z n).property.1).1) (hu _ p.property.1).1
    (fun n => (hv _ (z n).property.2).1) (hv _ p.property.2).1
    ((hu _ p.property.1).2.comp h₁) ((hv _ p.property.2).2.comp h₂)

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
variable (hρ : Function.Bijective (restrictToTorus F i ν ∅))
  (hK₀ : IsIwasawaCompact (Standard.parabolicHom i ν ∅) K)
  (μ₁ : Measure (normOneSubgroup F G))
  {n : ℕ} (e : (Fin n → ℝ) ≃ₗ[ℝ] RealCharacterParameter F (Standard.parabolicScheme i ν J.roots))
  (x : ℝ → Fin n → ℝ) (Y : V T)

/-- Truncation along a positive ray, evaluated along a path of imaginary parameters. -/
def truncatedPath (B : Λ → H → ℂ) (r t : ℝ) (q : NormOneRationalQuotient F G) : ℂ :=
  normOneTruncation hG hi D hK₀ hρ (r • Y) (fun g => B (imaginaryParameter F _ (e (x t))) g) q.out

/-- The standard expansion gives a common regular tail for a compact parameter interval. -/
theorem HasStandardScattering.intervalL2
    {v : H → ℂ} {f : C_c(H, ℂ)} {B : Λ → H → ℂ}
    (h : HasStandardScattering hG hi hν D J hK rho hs hc proj v f B)
    (hk : IsMaximalCompactSubgroup F G K)
    (hp : ∀ (T₀ : CommGroupScheme (Spec (CommRingCat.of F))) (j : T₀ ⟶ T),
      AdelicSiegelFactors.IsSiegelAlgebraicSetup F G T i ν T₀ j →
        AdelicSiegelFactors.IsPositiveTorusCompatible F G T i ν T₀ j K)
    (hr : IsClosedSubgroup rho) (hμ : μ₁.IsHaarMeasure)
    (hx : Continuous x) (hY : ∀ α ∈ simpleRelativeRoots i ν, 0 < eval T α Y) (L : ℝ) :
    ∀ᶠ r : ℝ in atTop, IntervalL2 (LeftCosetSpace.discreteQuotientMeasure (rationalNormOneSubgroup F G)
      (isDiscrete_rationalNormOneSubgroup F G) μ₁) L (truncatedPath hG hi D J hρ hK₀ e x Y B r) := by
  obtain ⟨m, u, b, DE, hu, hb, -, himag, he, hreg, -⟩ := h
  obtain ⟨c, hcont⟩ := localTruncatedEisensteinFamilyL2Continuity F G T i ν hG hi hν K hk hp D hρ hK₀ hK
    rho hs hc hr μ₁ hμ J m u b B DE hu hb he hreg n e (x '' Icc (-L) L) (isCompact_Icc.image hx)
    (fun y _ => himag ⟨e y, rfl⟩)
  have ht : ∀ᶠ r : ℝ in atTop, ∀ α ∈ simpleRelativeRoots i ν, c < eval T α (r • Y) := by
    have hfin := (ArthurRelative.finite_relativeRoots hG hi).subset (simpleRelativeRoots_subset_relativeRoots i ν)
    refine (eventually_all_finite hfin).mpr fun α hα => ?_
    simp only [map_smul, smul_eq_mul]
    exact (tendsto_id.atTop_mul_const (hY α hα)).eventually (eventually_gt_atTop c)
  filter_upwards [ht] with r hred
  intro t ht
  obtain ⟨hmem, hlim⟩ := hcont _ hred (x t) (mem_image_of_mem x ht)
  exact ⟨hmem, hlim.comp (hx.continuousWithinAt.tendsto_nhdsWithin_image)⟩

end Langlands.KazhdanPatterson.RankTwoMoments
