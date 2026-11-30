import Langlands.Covering.KazhdanPatterson.RootLiftConjugation
import Langlands.KTheory.ArchimedeanHilbertSymbol
import Mathlib.Analysis.Convex.Basic
import Mathlib.Topology.Algebra.Affine
import Mathlib.Topology.Covering.Basic
import Mathlib.Topology.Path

/-! # Canonical root lifts and the sign of real coroot defects -/

namespace Langlands.KazhdanPatterson

open Filter
open Matrix (SpecialLinearGroup)
open Matrix.SpecialLinearGroup (transvection)
open Set Topology unitInterval

section PowerLifts

variable {m : ℕ} {F W : Type*} [Field F] [TopologicalSpace F] [IsTopologicalRing F]
  [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
  {q : W →* SpecialLinearGroup (Fin m) F} (e : ℕ) (hq : Function.Surjective q)
  (hc : q.ker ≤ Subgroup.center W) (hk : ∀ z ∈ q.ker, z ^ e = 1)

private theorem continuous_slTransvection {i j : Fin m} (hij : i ≠ j) :
    Continuous (transvection (F := F) hij) := by
  apply continuous_induced_rng.mpr
  change Continuous (fun t : F => Matrix.transvection i j t)
  refine continuous_matrix fun k l => ?_
  by_cases h : i = k ∧ j = l
  · simp only [Matrix.transvection, Matrix.add_apply, Matrix.single_apply, ite_eq_left h]
    exact continuous_const.add continuous_id
  · simp only [Matrix.transvection, Matrix.add_apply, Matrix.single_apply, ite_eq_right h, add_zero]
    exact continuous_const

include hc hk in
/-- The canonical power lift as a continuous map into a central covering group. -/
noncomputable def transvectionPowerContinuousLift (hcov : IsCoveringMap q) {i j : Fin m} (hij : i ≠ j) :
    C(F, W) where
  toFun := transvectionPowerLift e hq hij
  continuous_toFun := by
    rw [continuous_iff_continuousAt]
    intro a
    let v (t : F) := transvection hij ((e : F)⁻¹ * t)
    have hv : Continuous v := (continuous_slTransvection hij).comp (continuous_const.mul continuous_id)
    let z := (hq (v a)).choose
    have hz : q z = v a := (hq (v a)).choose_spec
    let s := hcov.isLocalHomeomorph.localInverseAt z
    have hs : v a ∈ s.source := hz ▸ hcov.isLocalHomeomorph.apply_self_mem_localInverseAt_source (x := z)
    have ht : ContinuousAt (fun t => (s (v t)) ^ e) a :=
      ((s.continuousOn.continuousAt (s.open_source.mem_nhds hs)).comp hv.continuousAt).pow e
    apply ht.congr_of_eventuallyEq
    filter_upwards [hv.continuousAt.preimage_mem_nhds (s.open_source.mem_nhds hs)] with t ht
    exact transvectionPowerLift_eq_pow e hq hc hk hij t _
      (hcov.isLocalHomeomorph.apply_localInverseAt_of_mem ht)

include hc hk in
/-- The three-root power expression varies continuously with its unit parameter. No condition on
the image of `e` in the field is assumed; the expression is a lift of the signed Weyl matrix when
`(e : F) ≠ 0` (`rootWeylPowerLift_projects`), and projects to the identity when `(e : F) = 0`. -/
theorem continuous_rootWeylPowerLift (hcov : IsCoveringMap q) (i j : Fin m) (hij : i ≠ j) :
    Continuous (rootWeylPowerLift e hq i j hij) := by
  let hx := (transvectionPowerContinuousLift e hq hc hk hcov hij).continuous.comp Units.continuous_val
  let hy := (transvectionPowerContinuousLift e hq hc hk hcov hij.symm).continuous.comp Units.continuous_coe_inv.neg
  exact hx.mul (hy.mul hx)

end PowerLifts

section Signs

variable {r : ℕ} {W : Type*} [Group W] [TopologicalSpace W] [IsTopologicalGroup W]
  {q : W →* SpecialLinearGroup (Fin (r + 1)) ℝ}
  (hq : Function.Surjective q) (hc : q.ker ≤ Subgroup.center W)
  (hk : ∀ z ∈ q.ker, z ^ 2 = 1) (hcov : IsCoveringMap q)

private theorem two_ne_zero_real : ((2 : ℕ) : ℝ) ≠ 0 := by norm_num

local notation "L" => (powerMonomialLiftData 2 hq two_ne_zero_real)

include hc hk hcov in
/-- The normalized simple coroot lift is continuous on the real units. -/
theorem continuous_realPowerCoroot (i : Fin r) : Continuous ((L).simpleCoroot i) :=
  (continuous_rootWeylPowerLift 2 hq hc hk hcov i.castSucc i.succ _).mul continuous_const

include hc hk hcov in
/-- The underlying coroot defect is a continuous function of both real units. -/
theorem continuous_realPowerCorootDefect (i : Fin r) :
    Continuous (fun p : ℝˣ × ℝˣ => ((L).simpleCorootDefect i p.1 p.2).val) := by
  let h := continuous_realPowerCoroot hq hc hk hcov i
  exact ((h.comp continuous_fst).mul (h.comp continuous_snd)).mul
    (h.comp (continuous_fst.mul continuous_snd)).inv

private noncomputable def realUnitPath (a b : ℝˣ) (hs : (a : ℝ) < 0 ↔ (b : ℝ) < 0) : Path a b := by
  let p (t : I) := AffineMap.lineMap (a : ℝ) (b : ℝ) (t : ℝ)
  have hn (t : I) : p t ≠ 0 := by
    by_cases ha : (a : ℝ) < 0
    · exact ne_of_lt ((convex_Iio (𝕜 := ℝ) (0 : ℝ)).lineMap_mem ha (hs.mp ha) t.property)
    · have hp : 0 < (a : ℝ) := lt_of_le_of_ne (le_of_not_gt ha) a.ne_zero.symm
      have hq' : 0 < (b : ℝ) := lt_of_le_of_ne (le_of_not_gt (fun h => ha (hs.mpr h))) b.ne_zero.symm
      exact ne_of_gt ((convex_Ioi (𝕜 := ℝ) (0 : ℝ)).lineMap_mem hp hq' t.property)
  refine ⟨⟨fun t => Units.mk0 (p t) (hn t), ?_⟩, ?_, ?_⟩
  · apply (Units.isEmbedding_val₀ (G₀ := ℝ)).isInducing.continuous_iff.mpr
    exact AffineMap.lineMap_continuous.comp continuous_subtype_val
  · apply Units.ext
    change AffineMap.lineMap (a : ℝ) (b : ℝ) (0 : ℝ) = a
    rw [AffineMap.lineMap_apply_zero]
  · apply Units.ext
    change AffineMap.lineMap (a : ℝ) (b : ℝ) (1 : ℝ) = b
    rw [AffineMap.lineMap_apply_one]

include hc hk hcov in
/-- The defect is constant on each of the four sign components of a pair of real units. -/
theorem realPowerCorootDefect_eq_of_sign (i : Fin r) (a b a' b' : ℝˣ)
    (ha : (a : ℝ) < 0 ↔ (a' : ℝ) < 0) (hb : (b : ℝ) < 0 ↔ (b' : ℝ) < 0) :
    (L).simpleCorootDefect i a b = (L).simpleCorootDefect i a' b' := by
  let A := realUnitPath a a' ha
  let B := realUnitPath b b' hb
  let δ (p : ℝˣ × ℝˣ) := ((L).simpleCorootDefect i p.1 p.2).val
  let f := δ ∘ fun t : I => (A t, B t)
  have hδ : Continuous δ := continuous_realPowerCorootDefect hq hc hk hcov i
  have hp : Continuous (fun t : I => (A t, B t)) := A.continuous.prodMk B.continuous
  have hf : Continuous f := hδ.comp hp
  have he (t : I) : q (f t) = 1 := MonoidHom.mem_ker.mp ((L).simpleCorootDefect i (A t) (B t)).property
  apply Subtype.ext
  simpa only [f, δ, Function.comp_apply, Path.source, Path.target] using
    hcov.const_of_comp hf (fun x y => (he x).trans (he y).symm) 0 1

omit [TopologicalSpace W] [IsTopologicalGroup W] in
/-- At two negative unit parameters the defect is the square of the normalized lift of the
half-turn with parameters `-1` in the two adjacent coordinates. -/
theorem realPowerCorootDefect_negOne (i : Fin r) :
    ((L).simpleCorootDefect i (-1) (-1)).val = (L).simpleCoroot i (-1) ^ 2 := by
  change (L).simpleCoroot i (-1) * (L).simpleCoroot i (-1) * ((L).simpleCoroot i ((-1) * (-1)))⁻¹ = _
  rw [neg_mul_neg, one_mul, (L).simpleCoroot_one, inv_one, mul_one, pow_two]

include hc hk hcov in
/-- The real quadratic Hilbert symbol is the coroot defect when the half-turn lift squares to
    the nontrivial coefficient. -/
theorem realPowerCorootDefect_eq_hilbert (ι : rootsOfUnity 2 ℝ →* W) (i : Fin r)
    (hneg : (L).simpleCoroot i (-1) ^ 2 = ι KTheory.realQuadraticNegOne) (a b : ℝˣ) :
    ((L).simpleCorootDefect i a b).val = ι (KTheory.realQuadraticHilbertSymbol a b) := by
  rw [KTheory.realQuadraticHilbertSymbol_apply]
  by_cases ha : (a : ℝ) < 0
  · by_cases hb : (b : ℝ) < 0
    · rw [ite_eq_left ⟨ha, hb⟩, realPowerCorootDefect_eq_of_sign hq hc hk hcov i a b (-1) (-1)
        (by simpa using ha) (by simpa using hb), realPowerCorootDefect_negOne, hneg]
    · rw [ite_eq_right (fun h => hb h.2), realPowerCorootDefect_eq_of_sign hq hc hk hcov i a b a 1
        Iff.rfl (by simp [hb])]
      simp [MonomialLiftData.simpleCorootDefect, (L).simpleCoroot_one]
  · rw [ite_eq_right (fun h => ha h.1), realPowerCorootDefect_eq_of_sign hq hc hk hcov i a b 1 b
      (by simp [ha]) Iff.rfl]
    simp [MonomialLiftData.simpleCorootDefect, (L).simpleCoroot_one]

end Signs

end Langlands.KazhdanPatterson
