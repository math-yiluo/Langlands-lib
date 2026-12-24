import Langlands.ClassFieldTheory.Local.QuadraticNormIndex
import Langlands.AlgebraicGeometry.PointTopology.HenselianArchimedeanProof
import Mathlib.Algebra.Field.Shrink
import Mathlib.RingTheory.Finiteness.Small
import Mathlib.Topology.Algebra.Valued.NormedValued
import Mathlib.Analysis.Normed.Field.ProperSpace
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Deriv
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Topology.Algebra.Group.Neighborhood
import Mathlib.Analysis.Complex.Basic

/-! # The norm sign of a quadratic extension of a locally compact normed field -/

noncomputable section
open scoped Classical ValuativeRel
open Filter Topology TopologicalSpace Langlands.AlgebraicGeometry.PointTopology

namespace Langlands.Endoscopy.Cover.QuadraticSign

universe u

private theorem normed_small (E : Type u) [NontriviallyNormedField E] [LocallyCompactSpace E] :
    Small.{0} E := by
  have : ProperSpace E := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace E
  apply small_of_injective (f := fun x : E => fun n : ℕ => dist x (denseSeq E n))
  intro x y h
  have he := (denseRange_denseSeq E).equalizer (continuous_const.dist continuous_id :
    Continuous (fun z : E => dist x z)) (continuous_const.dist continuous_id :
    Continuous (fun z : E => dist y z)) h
  have := congrFun he y
  simpa using this

private theorem mul_nonNorm_small {E L : Type} [NontriviallyNormedField E] [LocallyCompactSpace E]
    [IsUltrametricDist E] [Field L] [Algebra E L] [IsGalois E L]
    (h : Module.finrank E L = 2) {x y : Eˣ}
    (hx : x ∉ (Units.map (Algebra.norm E : L →* E)).range)
    (hy : y ∉ (Units.map (Algebra.norm E : L →* E)).range) :
    x * y ∈ (Units.map (Algebra.norm E : L →* E)).range := by
  let := ValuativeRel.ofValuation (NormedField.valuation (K := E))
  let : (NormedField.valuation (K := E)).Compatible := Valuation.Compatible.ofValuation _
  let := NormedField.toValued (K := E)
  let : IsValuativeTopology E :=
    IsValuativeTopology.of_mem_nhds_zero_iff_vle (NormedField.valuation (K := E))
      (fun {s} => Valued.mem_nhds_zero)
  let : ValuativeRel.IsNontrivial E :=
    (ValuativeRel.isNontrivial_iff_isNontrivial (NormedField.valuation (K := E))).mpr inferInstance
  have : IsNonarchimedeanLocalField E := {}
  exact LocalClassField.mul_mem_range_norm_of_finrank_eq_two h hx hy

variable {E L : Type u} [NontriviallyNormedField E] [LocallyCompactSpace E]
  [Field L] [Algebra E L] [FiniteDimensional E L]

private theorem mul_nonNorm_ultra [IsUltrametricDist E] [IsGalois E L]
    (h : Module.finrank E L = 2) {x y : Eˣ}
    (hx : x ∉ (Units.map (Algebra.norm E : L →* E)).range)
    (hy : y ∉ (Units.map (Algebra.norm E : L →* E)).range) :
    x * y ∈ (Units.map (Algebra.norm E : L →* E)).range := by
  let := normed_small E
  let := Module.Finite.small.{0} E L
  let e := Shrink.ringEquiv.{0} E
  let l := Shrink.ringEquiv.{0} L
  let : NormedField (Shrink.{0} E) := NormedField.induced _ _ e e.injective
  have he : Isometry e := fun _ _ => rfl
  let : NontriviallyNormedField (Shrink.{0} E) := {
    non_trivial := by
      obtain ⟨x, hx⟩ := NormedField.exists_one_lt_norm E
      exact ⟨e.symm x, show 1 < ‖e (e.symm x)‖ by rwa [RingEquiv.apply_symm_apply]⟩ }
  have : LocallyCompactSpace (Shrink.{0} E) :=
    he.isEmbedding.locallyCompactSpace (by rw [e.surjective.range_eq]; exact isClosed_univ.isLocallyClosed)
  have : IsUltrametricDist (Shrink.{0} E) := by
    apply IsUltrametricDist.isUltrametricDist_of_forall_norm_add_le_max_norm
    intro a b
    change ‖e (a + b)‖ ≤ max ‖e a‖ ‖e b‖
    rw [map_add]
    exact IsUltrametricDist.norm_add_le_max _ _
  let : Algebra (Shrink.{0} E) (Shrink.{0} L) :=
    (l.symm.toRingHom.comp ((algebraMap E L).comp e.toRingHom)).toAlgebra
  have hc : (algebraMap (Shrink.{0} E) (Shrink.{0} L)).comp e.symm.toRingHom =
      l.symm.toRingHom.comp (algebraMap E L) := by
    apply RingHom.ext
    intro a
    change l.symm (algebraMap E L (e (e.symm a))) = l.symm (algebraMap E L a)
    rw [RingEquiv.apply_symm_apply]
  have hg : IsGalois (Shrink.{0} E) (Shrink.{0} L) :=
    IsGalois.of_equiv_equiv (f := e.symm) (g := l.symm) hc
  have hd := (Algebra.finrank_eq_of_equiv_equiv e.symm l.symm hc).symm.trans h
  let j := Units.mapEquiv e.symm.toMulEquiv
  let k := Units.mapEquiv l.symm.toMulEquiv
  have hn : ∀ a : Eˣ, j a ∈ (Units.map (Algebra.norm (Shrink.{0} E) : Shrink.{0} L →* _)).range ↔
      a ∈ (Units.map (Algebra.norm E : L →* E)).range := by
    intro a
    rw [MonoidHom.mem_range, MonoidHom.mem_range, k.surjective.exists]
    refine exists_congr fun z => ?_
    have heq : Units.map (Algebra.norm (Shrink.{0} E) : Shrink.{0} L →* _) (k z) =
        j (Units.map (Algebra.norm E : L →* E) z) := by
      apply Units.ext
      change _ = e.symm (Algebra.norm E (z : L))
      rw [Algebra.norm_eq_of_equiv_equiv e.symm l.symm hc, RingEquiv.apply_symm_apply]
      rfl
    rw [heq, j.injective.eq_iff]
  rw [← hn, map_mul]
  exact mul_nonNorm_small hd (mt (hn x).mp hx) (mt (hn y).mp hy)

omit [LocallyCompactSpace E] in
private theorem norm_of_square (h : Module.finrank E L = 2) {x : Eˣ}
    (hx : IsSquare (x : E)) : x ∈ (Units.map (Algebra.norm E : L →* E)).range := by
  obtain ⟨z, hz⟩ := hx
  have hz0 : z ≠ 0 := fun he => x.ne_zero (by rw [hz, he, zero_mul])
  refine ⟨Units.mk0 (algebraMap E L z) ((map_ne_zero _).mpr hz0), Units.ext ?_⟩
  change Algebra.norm E (algebraMap E L z) = (x : E)
  rw [Algebra.norm_algebraMap, h, pow_two, hz]

variable [CharZero E]

private theorem mul_nonNorm (h : Module.finrank E L = 2) {x y : Eˣ}
    (hx : x ∉ (Units.map (Algebra.norm E : L →* E)).range)
    (hy : y ∉ (Units.map (Algebra.norm E : L →* E)).range) :
    x * y ∈ (Units.map (Algebra.norm E : L →* E)).range := by
  have : Algebra.IsQuadraticExtension E L := ⟨h⟩
  by_cases hu : IsUltrametricDist E
  · exact mul_nonNorm_ultra h hx hy
  have : ProperSpace E := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace E
  obtain ⟨_, _, _, _, _, hE | ⟨_, hE⟩⟩ := HenselianArchimedean.exists_of_isHenselianValuedField hu
    (CompleteHenselian.isHenselianValuedField_of_not_isUltrametricDist hu)
  · obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (x : E) (n := 2) (by decide)
    exact (hx (norm_of_square h ⟨z, by rw [← hz, pow_two]⟩)).elim
  · have h1 := IsRealClosed.isSquare_neg_of_not_isSquare (mt (norm_of_square h) hx)
    have h2 := IsRealClosed.isSquare_neg_of_not_isSquare (mt (norm_of_square h) hy)
    apply norm_of_square h
    simpa only [neg_mul_neg, Units.val_mul] using h1.mul h2

/-- The indicator with values `1` and `-1` of the norm subgroup, as a character. -/
theorem exists_sign (h : Module.finrank E L = 2) :
    ∃ η : Eˣ →* ℂˣ, Continuous η ∧ ∀ x, η x =
      if x ∈ (Units.map (Algebra.norm E : L →* E)).range then 1 else -1 := by
  let H := (Units.map (Algebra.norm E : L →* E)).range
  let η : Eˣ →* ℂˣ := {
    toFun x := if x ∈ H then 1 else -1
    map_one' := ite_eq_left H.one_mem
    map_mul' x y := by
      by_cases hx : x ∈ H
      · rw [H.mul_mem_cancel_left hx, ite_eq_left hx, one_mul]
      by_cases hy : y ∈ H
      · rw [H.mul_mem_cancel_right hy, ite_eq_left hy, mul_one]
      rw [ite_eq_right hx, ite_eq_right hy, ite_eq_left (mul_nonNorm h hx hy), neg_mul_neg, one_mul] }
  refine ⟨η, ?_, fun _ => rfl⟩
  have : ProperSpace E := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace E
  have hs : Set.range (fun x : E => x ^ 2) ∈ 𝓝 (1 : E) := by
    have he := (hasStrictDerivAt_pow 2 (1 : E)).map_nhds_eq (by norm_num)
    rw [one_pow] at he
    rw [← he]
    exact Filter.range_mem_map
  apply continuous_of_continuousAt_one η
  have he : η =ᶠ[𝓝 (1 : Eˣ)] fun _ => 1 := by
    filter_upwards [Units.continuous_val.continuousAt.preimage_mem_nhds hs] with x hx
    obtain ⟨z, hz⟩ := hx
    exact ite_eq_left (show x ∈ H from norm_of_square h ⟨z, hz.symm.trans (pow_two z)⟩)
  exact continuousAt_const.congr he.symm

end Langlands.Endoscopy.Cover.QuadraticSign
