import Langlands.Global.AdelicCharacteristicRegionCompact
import Langlands.Global.AdelicTruncationSectorGeometry
import Langlands.Global.ArthurTruncationRay
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Exhaustion by characteristic regions along a strict sector -/

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory Filter Set
open scoped CategoryTheory.MonObj Pointwise Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme GroupScheme.RealTorusSpace AdelicGroupPoints AdelicSiegelFactors

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G)
  {K : Subgroup (AdelicGroupPoints F G)} (hK : IsIwasawaCompact (fam.p fam.bot) K)
  (C : CompactFactors F G (Standard.unipotentScheme fam.i fam.ν ∅)
    (Standard.leviScheme fam.i fam.ν ∅)) (T₀ : V fam.T)

local notation "R" => fam.truncationRegion hK C T₀
local notation "Δ" => simpleRelativeRoots fam.i fam.ν

/-- Increasing all simple-root evaluations of the cutoff gives inclusion of the
characteristic regions. The lower parameter is fixed. -/
theorem truncationRegion_subset_of_simple_sub_pos {S T : V fam.T}
    (hST : ∀ α ∈ Δ, 0 < eval fam.T α (T - S)) : R S ⊆ R T := by
  let hG := fam.connectedReductive
  let hi := fam.maximalSplit
  let D := fam.coroots
  let H := fam.isIwasawaCompact_standardBot hK
  let hρ := fam.bijective_restrictToTorus_bot
  let J := ArthurTruncation.simpleFinset fam.ν hG hi
  have hJ : (J : Set (characterLattice fam.T)) = Δ := ArthurTruncation.coe_simpleFinset hG hi
  have hCh : ArthurTruncation.characteristicChamber fam.ν hG hi D T₀ S ⊆
      ArthurTruncation.characteristicChamber fam.ν hG hi D T₀ T := by
    intro X hx
    refine ⟨hx.1, fun α hα => ⟨(hx.2 α hα).1, ?_⟩⟩
    let w := ArthurRelative.weight hG hi fam.ν D (J : Set (characterLattice fam.T)) α
    have hαΔ : α ∈ Δ := hJ ▸ hα
    have hpos : 0 < w (T - S) := by
      dsimp only [w]
      rw [hJ]
      exact ArthurTruncation.fullWeight_pos_of_simple_pos hG hi fam.generic D hST hαΔ
    change w (X - T) ≤ 0
    rw [show X - T = (X - S) - (T - S) by abel, map_sub]
    exact sub_nonpos.mpr ((hx.2 α hα).2.trans hpos.le)
  have hL : ArthurTruncation.leviHeightSet hi H hρ
      (ArthurTruncation.characteristicChamber fam.ν hG hi D T₀ S) ⊆
      ArthurTruncation.leviHeightSet hi H hρ
        (ArthurTruncation.characteristicChamber fam.ν hG hi D T₀ T) := by
    rintro x ⟨m, hm, hx, hh⟩
    exact ⟨m, hm, hx, hCh hh⟩
  apply Set.image_mono
  intro g hg
  exact Set.mul_subset_mul (Set.mul_subset_mul subset_rfl hL) subset_rfl hg

/-- For exhaustive characteristic regions, every norm-one rational class eventually lies in
the cutoff region as the parameter tends to infinity on any strictly dominant sector. -/
def CharacteristicSectorExhaustionStatement : Prop :=
  (∀ q : NormOneRationalQuotient F G, ∃ T, q ∈ R T) →
  ∀ {n : ℕ} (eT : V fam.T ≃ₗ[ℝ] (Fin n → ℝ)) (δ : ℝ), 0 < δ →
  ∀ q : NormOneRationalQuotient F G,
    ∀ᶠ t in comap (fun t : Fin n → ℝ => ‖t‖) atTop ⊓ 𝓟 (fam.truncationSector eT δ),
      q ∈ R (eT.symm t)

set_option maxHeartbeats 1500000 in
theorem characteristicSectorExhaustion : fam.CharacteristicSectorExhaustionStatement hK C T₀ := by
  intro hCover n eT δ hδ q
  let B := fam.truncationSector eT δ
  let l := comap (fun t : Fin n → ℝ => ‖t‖) atTop ⊓ 𝓟 B
  obtain ⟨S, hS⟩ := hCover q
  have hn : Tendsto (fun t : Fin n → ℝ => ‖t‖) l atTop := tendsto_comap.mono_left inf_le_left
  have hB : ∀ᶠ t in l, t ∈ B :=
    (eventually_principal.mpr (subset_rfl : B ⊆ B)).filter_mono inf_le_right
  have hRoots : (simpleRelativeRoots fam.i fam.ν).Finite :=
    fam.maximalSplit.isSplitSubtorus.1.finite_simpleRelativeRoots fam.i fam.ν
  have hDiff : ∀ᶠ t in l, ∀ α ∈ Δ, 0 < eval fam.T α (eT.symm t - S) := by
    refine (eventually_all_finite hRoots).2 fun α hα => ?_
    filter_upwards [hB, hn.eventually_ge_atTop ((eval fam.T α S + 1) / δ)] with t ht hr
    have h := (mul_comm _ δ ▸ (div_le_iff₀ hδ).mp hr : eval fam.T α S + 1 ≤ δ * ‖t‖).trans
      (ht.2 α hα)
    rw [map_sub]
    linarith
  exact hDiff.mono fun t ht => fam.truncationRegion_subset_of_simple_sub_pos hK C T₀ ht hS

/-- Dominated convergence identifies the limit over characteristic regions on a strict
sector with the integral over the full norm-one quotient. -/
def CharacteristicSectorIntegralLimitStatement : Prop :=
  C.compactSubgroup = K → ArthurTruncation.IsRationalCovering C →
  (∀ q : NormOneRationalQuotient F G, ∃ T, q ∈ R T) →
  ∀ {n : ℕ} (eT : V fam.T ≃ₗ[ℝ] (Fin n → ℝ)) (δ : ℝ), 0 < δ →
  ∀ (f : NormOneRationalQuotient F G → ℂ),
    let m := normOneRationalQuotientHaarMeasure F G
    Integrable f m →
    Tendsto (fun t : Fin n → ℝ => ∫ q in R (eT.symm t), f q ∂m)
      (comap (fun t : Fin n → ℝ => ‖t‖) atTop ⊓ 𝓟 (fam.truncationSector eT δ))
      (𝓝 (∫ q, f q ∂m))

set_option maxHeartbeats 1800000 in
theorem characteristicSectorIntegralLimit : fam.CharacteristicSectorIntegralLimitStatement hK C T₀ := by
  intro hC hcov hCover n eT δ hδ f m hInt
  let l := comap (fun t : Fin n → ℝ => ‖t‖) atTop ⊓ 𝓟 (fam.truncationSector eT δ)
  let I (t : Fin n → ℝ) := (R (eT.symm t)).indicator f
  have hMeas (t : Fin n → ℝ) : MeasurableSet (R (eT.symm t)) :=
    (ArthurTruncation.characteristicRegion_compact fam.connectedReductive fam.maximalSplit fam.coroots
      (fam.isIwasawaCompact_standardBot hK) fam.bijective_restrictToTorus_bot fam.generic C hC hcov
      T₀ (eT.symm t)).isClosed.measurableSet
  have hLim : Tendsto (fun t => ∫ q, I t q ∂m) l (𝓝 (∫ q, f q ∂m)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun q => ‖f q‖)
      (Eventually.of_forall fun t => hInt.aestronglyMeasurable.indicator (hMeas t))
      (Eventually.of_forall fun _ => ae_of_all _ fun q => norm_indicator_le_norm_self f q) hInt.norm
    refine ae_of_all _ fun q => ?_
    refine tendsto_const_nhds.congr' ?_
    exact (fam.characteristicSectorExhaustion hK C T₀ hCover eT δ hδ q).mono fun t ht =>
      (indicator_of_mem ht f).symm
  exact hLim.congr' (Eventually.of_forall fun t => integral_indicator (hMeas t))

end Langlands.Global.StandardParabolicFamily
