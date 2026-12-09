import Langlands.Representation.NormalizedIntertwining.Archimedean.UnnormalizedAdjointReduction
import Langlands.Representation.NormalizedIntertwining.Archimedean.CoefficientBounds
import Langlands.Representation.NormalizedIntertwining.Archimedean.IntertwiningMajorantIntegrabilityProof

/-!
# Proof of the reduction of the archimedean unnormalized adjoint identity

`unnormalizedAdjointReduction : UnnormalizedAdjointReductionStatement`: the matrix coefficients
of the blocks imply the adjoint identity of the archimedean unnormalized intertwining integrals.
See the paired Markdown.
-/

noncomputable section

open MeasureTheory
open scoped Manifold ContDiff Matrix.Norms.Operator NNReal

set_option backward.isDefEq.respectTransparency false

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean Langlands.HarmonicAnalysis

local instance unitaryBorelUR {F : Type} [RCLike F] {n : ℕ} : MeasurableSpace (unitaryCompact F n) :=
  borel _
local instance unitaryBorelSpaceUR {F : Type} [RCLike F] {n : ℕ} :
    BorelSpace (unitaryCompact F n) := ⟨rfl⟩
local instance unitaryCompactSpaceUR {F : Type} [RCLike F] {n : ℕ} :
    CompactSpace (unitaryCompact F n) :=
  compactSpace_unitaryCompact_rclike n
local instance glBorelUR {F : Type} [RCLike F] {n : ℕ} :
    MeasurableSpace (Langlands.GeneralLinear n F) := borel _
local instance glBorelSpaceUR {F : Type} [RCLike F] {n : ℕ} :
    BorelSpace (Langlands.GeneralLinear n F) := ⟨rfl⟩

/-- **The reduction over one field.** Over an `RCLike` field with its Borel σ-algebra and a smooth
Iwasawa factor `κ`, the matrix coefficients of the blocks, the exchange of the radical integrals
and the integrability of the majorants give the adjoint identity of the unnormalized intertwining
integrals. -/
theorem unnormalizedAdjointFor_of (F : Type) [RCLike F] [MeasurableSpace F] [BorelSpace F]
    (κ : ∀ n, LeviTensor.CompactFactor F n) (hBMC : BlockMatrixCoefficientFor F)
    (hRE : RadicalExchangeFor F) (hMI : IntertwiningMajorantIntegrabilityFor F) :
    UnnormalizedAdjointFor F := by
  intro μF N B π hirr h hskew σ H₀ H hH₀ hH μ hμ
  obtain ⟨c, hc⟩ := hMI μF N B σ 0
  refine ⟨c, fun s hs A A' hA hA' f g hvals => ?_⟩
  -- block data from the matrix coefficients
  let μK : ∀ i, Measure (unitaryCompact F (B.size i)) := fun _ => Measure.haar
  have hB := fun i => hBMC (B.size i) (π i) (hirr i) (h i) (hskew i) (μK i) inferInstance
  have hi : ∀ i (u : (π i).KFinite), ∃ θ, ∀ w : (π i).KFinite, (h i).inner u w =
      orbitFunctional (μK i) θ (w : Langlands.GeneralLinear (B.size i) F → ℂ) :=
    fun i => (hB i).1
  have hii : ∀ i (u v : (π i).KFinite)
      (θu θv : Langlands.GeneralLinear (B.size i) F →₀ C(unitaryCompact F (B.size i), ℂ)),
      (∀ w : (π i).KFinite, (h i).inner u w =
        orbitFunctional (μK i) θu (w : Langlands.GeneralLinear (B.size i) F → ℂ)) →
      (∀ w : (π i).KFinite, (h i).inner v w =
        orbitFunctional (μK i) θv (w : Langlands.GeneralLinear (B.size i) F → ℂ)) →
      ∀ x, orbitFunctional (μK i) θu (fun y => (v : Langlands.GeneralLinear (B.size i) F → ℂ)
          (y * x)) =
        starRingEnd ℂ (orbitFunctional (μK i) θv
          (fun y => (u : Langlands.GeneralLinear (B.size i) F → ℂ) (y * x⁻¹))) :=
    fun i u v θu θv hu hv x => ((hB i).2 u v θu θv hu hv x).1
  have hiii : ∀ i (u v : (π i).KFinite)
      (θu : Langlands.GeneralLinear (B.size i) F →₀ C(unitaryCompact F (B.size i), ℂ)),
      (∀ w : (π i).KFinite, (h i).inner u w =
        orbitFunctional (μK i) θu (w : Langlands.GeneralLinear (B.size i) F → ℂ)) →
      ∀ x, ‖orbitFunctional (μK i) θu (fun y => (v : Langlands.GeneralLinear (B.size i) F → ℂ)
          (y * x))‖ ≤
        Real.sqrt ((h i).inner u u).re * Real.sqrt ((h i).inner v v).re := by
    intro i u v θu hu x
    obtain ⟨θv, hv⟩ := (hB i).1 v
    exact ((hB i).2 u v θu θv hu hv x).2
  have hf := unipotent_invariant_of_mem_inducedSpace f.2.1
  have hgU := unipotent_invariant_of_mem_inducedSpace g.2.1
  have hfc : Continuous (f : Langlands.GeneralLinear N F → ℂ) := f.2.1.1.continuous
  have hgc : Continuous (g : Langlands.GeneralLinear N F → ℂ) := g.2.1.1.continuous
  -- the expansion of the values of `f` on `K`
  obtain ⟨ι, hι, x, e, he, hexp⟩ := exists_slice_expansion_mem f
  have he' : ∀ a, e a ∈ kFiniteLeviProduct π := fun a =>
    (Submodule.span_le.mpr (Set.range_subset_iff.mpr fun k => (hvals k).1)) (he a)
  choose E hE using fun a => exists_tensorDatum (μK := μK) hi (he' a)
  have hexpE : ∀ k : unitaryCompact F N, slice B s (f : Langlands.GeneralLinear N F → ℂ) k =
      ∑ a, (f : Langlands.GeneralLinear N F → ℂ) (x a * k) • (E a).toFun := fun k => by
    simp only [hE]
    exact hexp k
  -- the expansion of the values of `g` on `K`
  obtain ⟨ι', hι', x', e', he'', hexp'⟩ := exists_slice_expansion_mem g
  have he''' : ∀ b, leviPullback σ (e' b) ∈ kFiniteLeviProduct π := fun b =>
    leviPullback_mem σ ((Submodule.span_le.mpr
      (Set.range_subset_iff.mpr fun k => (hvals k).2.2.2)) (he'' b))
  choose E' hE' using fun b => exists_tensorDatum (μK := μK) hi (he''' b)
  have hexpE' : ∀ k : unitaryCompact F N,
      leviPullback σ (slice (permutedShape B σ) (permutedParameter σ fun i => -star (s i))
        (g : Langlands.GeneralLinear N F → ℂ) k) =
      ∑ b, (g : Langlands.GeneralLinear N F → ℂ) (x' b * k) • (E' b).toFun := fun k => by
    rw [hexp' k]
    funext m
    simp [leviPullback, hE', Finset.sum_apply]
  -- the coefficient function
  have hrep := gValue_rep (κ N) σ (permutedParameter σ fun i => -star (s i)) hi hgU
    (fun k => (hvals k).2.2.2)
  have hΨc := continuous_coefficientFunction (κ N) σ s (permutedParameter σ fun i => -star (s i))
    x E hfc hgc
  obtain ⟨C, hC⟩ := exists_norm_coefficientFunction_le (κ N) σ s
    (permutedParameter σ fun i => -star (s i)) hiii x E x' E' hfc hgc hgU hexpE'
  have hmaj := hc (fun i => (s i).re) (fun ij hij => by simpa using hs ij hij)
    (leviMajorant (κ N) s) (continuous_leviMajorant (κ N) s) (fun m u hu k hk => by
      rw [leviMajorant_levi_unipotent (κ N) s m hu hk, Real.rpow_zero, mul_one,
        abs_of_nonneg (Finset.prod_nonneg fun i _ => Real.rpow_nonneg (NNReal.coe_nonneg _) _)])
    1
  have hint := integrable_forward_of_le (κ N) σ s μF μ hΨc hC hmaj
  have hexch := hRE N μF.measure μF.isAddHaar μ hμ B σ _ hΨc.measurable
    (fun c₁ hc₁ hc₁' z => coefficientFunction_common_mul (κ N) σ s _ hii x E hf hexpE hgU hrep
      hc₁ hc₁' z)
    (fun m z => coefficientFunction_levi_mul (κ N) σ s hii x E hf hexpE hgU hrep m z) hint
  -- the two sides
  have hw : weylRepresentative F B σ ∈ unitaryCompact F N :=
    weylRepresentative_mem_unitaryCompact B σ
  have ht : weylRepresentative F (permutedShape B σ) σ⁻¹ * weylRepresentative F B σ ∈
      unitaryCompact F N := reverseWeylProduct_mem_unitaryCompact B σ
  calc _ = ∫ k : unitaryCompact F N, ∫ y, coefficientFunction (κ N) σ s
          (permutedParameter σ fun i => -star (s i)) x E (f : Langlands.GeneralLinear N F → ℂ)
          (g : Langlands.GeneralLinear N F → ℂ)
          ((weylRepresentative F B σ)⁻¹ * inversionRadical F B σ y * k)
          ∂(Measure.pi fun _ => μF.measure) ∂μ :=
        integral_congr_ae (Filter.Eventually.of_forall fun k =>
          pairing_forward σ (κ N) hi hii x E H₀ hH₀ μF f g hexpE H hH hA k (hvals k).2.2.2
            (hvals k).2.2.1)
    _ = ∫ k : unitaryCompact F N, ∫ y, coefficientFunction (κ N) σ s
          (permutedParameter σ fun i => -star (s i)) x E (f : Langlands.GeneralLinear N F → ℂ)
          (g : Langlands.GeneralLinear N F → ℂ)
          ((weylRepresentative F B σ)⁻¹ * inversionRadical F B σ y * weylRepresentative F B σ *
            k) ∂(Measure.pi fun _ => μF.measure) ∂μ := by
        rw [← integral_mul_left_eq_self _ (⟨_, hw⟩ : unitaryCompact F N)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        simp only [Subgroup.coe_mul, mul_assoc]
    _ = ∫ k : unitaryCompact F N, ∫ y, coefficientFunction (κ N) σ s
          (permutedParameter σ fun i => -star (s i)) x E (f : Langlands.GeneralLinear N F → ℂ)
          (g : Langlands.GeneralLinear N F → ℂ)
          ((weylRepresentative F (permutedShape B σ) σ⁻¹ * weylRepresentative F B σ)⁻¹ *
            inversionRadical F (permutedShape B σ) σ⁻¹ y *
              (weylRepresentative F (permutedShape B σ) σ⁻¹ * weylRepresentative F B σ) * k)
          ∂(Measure.pi fun _ => μF.measure) ∂μ := hexch
    _ = ∫ k : unitaryCompact F N, ∫ y, coefficientFunction (κ N) σ s
          (permutedParameter σ fun i => -star (s i)) x E (f : Langlands.GeneralLinear N F → ℂ)
          (g : Langlands.GeneralLinear N F → ℂ)
          ((weylRepresentative F (permutedShape B σ) σ⁻¹ * weylRepresentative F B σ)⁻¹ *
            inversionRadical F (permutedShape B σ) σ⁻¹ y * k)
          ∂(Measure.pi fun _ => μF.measure) ∂μ := by
        symm
        rw [← integral_mul_left_eq_self _ (⟨_, ht⟩ : unitaryCompact F N)]
        refine integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
        refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
        simp only [Subgroup.coe_mul, mul_assoc]
    _ = _ := integral_congr_ae (Filter.Eventually.of_forall fun k =>
          (pairing_reverse σ (κ N) hi hii x E H₀ hH₀ μF f g hexpE hA' hrep k (hvals k).2.1
            (hvals ⟨_, mul_mem ht k.2⟩).1).symm)

/-- **The reduction**: the matrix coefficients of the blocks imply the adjoint identity of the
archimedean unnormalized intertwining integrals. -/
theorem unnormalizedAdjointReduction : UnnormalizedAdjointReductionStatement := fun hBMC =>
  ⟨unnormalizedAdjointFor_of ℝ LeviTensor.realCompactFactor hBMC.1 radicalExchange.1
      intertwiningMajorantIntegrability.1,
    unnormalizedAdjointFor_of ℂ LeviTensor.complexCompactFactor hBMC.2 radicalExchange.2
      intertwiningMajorantIntegrability.2⟩

end Langlands.NormalizedIntertwining.Archimedean
