import Langlands.Endoscopy.LieKernel.CartanSaturationDerived
import Langlands.Endoscopy.LieKernel.CartanSaturationSections

/-! # Centre descent for compact saturation bounds -/

noncomputable section
namespace Langlands.Endoscopy.LieKernel.CartanSaturation
open LieAlgebra Module Weighted Langlands.Algebra MeasureTheory HarmonicAnalysis Set
open scoped ENNReal NNReal

universe u v
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {L : Type v} [LieRing L] [LieAlgebra F L]
  [FiniteDimensional F L] [TopologicalSpace L] [IsModuleTopology F L]

local notation "Z" => LieAlgebra.center F L
local notation "D" => LieAlgebra.derivedSeries F L 1
local notation "E" => centerProdDerivedEquiv (K := F) (L := L)
variable [IsKilling F (L ⧸ LieAlgebra.center F L)] [IsKilling F (derivedSeries F L 1)]
  [TopologicalSpace (derivedSeries F L 1)] [IsModuleTopology F (derivedSeries F L 1)]
  {T : Submodule F L}
local notation "T'" => Submodule.comap (LieHom.toLinearMap (LieIdeal.incl D)) T

omit [IsKilling F (derivedSeries F L 1)] in
private lemma regular_section (ht : (Z).toSubmodule ≤ T) {B : Set T} {δ : ℝ}
    (hB : Regular T B δ) (z : Z) [TopologicalSpace Z] [IsModuleTopology F Z] :
    Regular T' (Prod.mk z ⁻¹' (splitParam ht ⁻¹' B)) δ := by
  refine ⟨(hB.1.preimage (continuous_of_linearMap' (splitParam ht).toLinearMap)).preimage
    (continuous_const.prodMk continuous_id), hB.2.1, ?_⟩
  intro x hx
  obtain ⟨hk, hd⟩ := hB.2.2 (splitParam ht (z, x)) hx
  refine ⟨ker_splitParam ht z x hk, ?_⟩
  rw [lieDiscriminantFactor, discriminant_derived, splitParam_val,
    derivedPart_centerProdDerivedEquiv] at hd
  exact hd

variable [MeasurableSpace L] [BorelSpace L] [MeasurableSpace (derivedSeries F L 1)]
  [BorelSpace (derivedSeries F L 1)]

private lemma split_bound (ht : (Z).toSubmodule ≤ T) (hab : ∀ x ∈ T, ∀ y ∈ T, ⁅x, y⁆ = 0)
    (ih : CompactBound F D) (μ : Measure L) [μ.IsAddHaarMeasure]
    (ν : Measure T) [ν.IsAddHaarMeasure] (K : Set L) (hK : IsCompact K) : Bound T μ ν K := by
  let : TopologicalSpace Z := moduleTopology F Z
  have : IsModuleTopology F Z := ⟨rfl⟩
  borelize (↥Z)
  have := IsModuleTopology.isTopologicalAddGroup F Z
  have := IsModuleTopology.isTopologicalAddGroup F D
  have := IsModuleTopology.isTopologicalAddGroup F T'
  have := t2Space_of_finiteDimensional F Z
  have := t2Space_of_finiteDimensional F D
  have := t2Space_of_finiteDimensional F T'
  have := locallyCompactSpace_of_finiteDimensional F Z
  have := locallyCompactSpace_of_finiteDimensional F D
  have := locallyCompactSpace_of_finiteDimensional F T'
  have := secondCountableTopology_of_finiteDimensional F Z
  have := secondCountableTopology_of_finiteDimensional F D
  have := secondCountableTopology_of_finiteDimensional F T'
  let ρ : Measure Z := Measure.addHaar
  let σ : Measure D := Measure.addHaar
  let τ : Measure T' := Measure.addHaar
  let e := (E).toLinearEquiv
  let t := splitParam ht
  obtain ⟨c, hc⟩ := preimage_volume μ (ρ.prod σ) e.symm
  obtain ⟨d, hd⟩ := preimage_volume (ρ.prod τ) ν t
  let A := (fun w => (e.symm w).2) '' K
  have hA : IsCompact A := hK.image (continuous_of_linearMap' e.symm.toLinearMap).snd
  have hcomm : ∀ x ∈ T', ∀ y ∈ T', ⁅x, y⁆ = 0 := by
    intro x hx y hy
    exact Subtype.ext (hab _ hx _ hy)
  obtain ⟨C, hC⟩ := ih T' hcomm σ τ A hA
  refine ⟨c * C * d, fun B δ hB => ?_⟩
  let S := K ∩ sat F (T.subtype '' B)
  have hμ : μ S = (c : ℝ≥0∞) * (ρ.prod σ) (e ⁻¹' S) := by
    rw [← hc, preimage_preimage, show (fun x => e (e.symm x)) = id from e.self_comp_symm, preimage_id]
  rw [hμ]
  let R := fun (x : T') (y : D) => y ∈ A ∧ y ∈ sat F {x.val}
  have hsub : ∀ p ∈ e ⁻¹' S, ∃ x, (p.1, x) ∈ t ⁻¹' B ∧ R x p.2 := by
    intro p hp
    obtain ⟨x, hx, hy⟩ := sat_splitParam ht p hp.2
    exact ⟨x, hx, ⟨e p, hp.1, congrArg Prod.snd (e.symm_apply_apply p)⟩, hy⟩
  have hopen : IsOpen (t ⁻¹' B) := hB.1.preimage (continuous_of_linearMap' t.toLinearMap)
  have hsec (z : Z) : σ {y | ∃ x, (z, x) ∈ t ⁻¹' B ∧ R x y} ≤
      (C : ℝ≥0∞) * ENNReal.ofReal δ * τ (Prod.mk z ⁻¹' (t ⁻¹' B)) := by
    refine (measure_mono ?_).trans (hC _ _ (regular_section ht hB z))
    rintro y ⟨x, hx, hy, w, hw, g, hg, he⟩
    obtain rfl : w = x.val := hw
    exact ⟨hy, x.val, ⟨x, hx, rfl⟩, g, hg, he⟩
  refine (mul_le_mul_right (prod_le_of_sections ρ τ σ R _ hopen _ hsub _ hsec) _).trans_eq ?_
  rw [hd B, ENNReal.coe_mul, ENNReal.coe_mul]
  ac_rfl

/-- A nonzero central summand reduces the estimate to the strictly smaller
Killing algebra given by the first derived ideal. -/
theorem centerDescent : CenterDescentStatement.{u,v} := by
  intro F _ _ _ _ _ L _ _ _ _ _ _ _ _ hz ih T hab μ _ ν _ K hK
  by_cases ht : (LieAlgebra.center F L).toSubmodule ≤ T
  · have hr := HasCentralRadical.radical_eq_center (R := F) (L := L)
    have := isKilling_centerQuotient hr
    have := isKilling_derived_of_radical_eq_center hr
    let : TopologicalSpace (derivedSeries F L 1) := moduleTopology F _
    have : IsModuleTopology F (derivedSeries F L 1) := ⟨rfl⟩
    borelize (↥(derivedSeries F L 1))
    have hd : finrank F (derivedSeries F L 1) < finrank F L := by
      have hs := (centerProdDerivedEquiv (K := F) (L := L)).toLinearEquiv.finrank_eq
      rw [finrank_prod] at hs
      have hp : 0 < finrank F (LieAlgebra.center F L) := by
        apply Nat.pos_of_ne_zero
        intro h
        exact hz (LieSubmodule.toSubmodule_injective (Submodule.finrank_eq_zero.mp h))
      omega
    exact split_bound ht hab (ih hd) μ ν K hK
  · refine ⟨0, fun B δ hB => ?_⟩
    have hb : B = ∅ := eq_empty_of_forall_notMem fun x hx =>
      ht (center_le_of_kernel (hB.2.2 x hx).1)
    simp [hb, sat]

end Langlands.Endoscopy.LieKernel.CartanSaturation
