import Langlands.Endoscopy.EllipticSL2.GroupIntegral
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! # Uniform support and continuity along the regular elliptic torus -/

noncomputable section

open scoped MatrixGroups Topology
open Filter MeasureTheory

namespace Langlands.Endoscopy.EllipticSL2

attribute [local instance high] torusTopology
attribute [local instance] torus_isTopologicalGroup torus_t2 torus_compact sl2_locallyCompact

variable {F : Type} [NormedField F] {d : F} {z : Torus d} {f : SL(2, F) → ℂ}

theorem torus_im_continuous (d : F) : Continuous (fun z : Torus d => z.val.val.im) := by
  have h := (embed_isEmbedding d).continuous
  change Continuous (fun z : Torus d => (embed d z).val 0 1)
  exact (Matrix.SpecialLinearGroup.isClosedEmbedding_val.continuous.comp h).matrix_elem 0 1

theorem orbitRep_continuous (d : F) (u : Fˣ) (i : Bool) :
    Continuous (fun z : Torus d => orbitRep z u i) :=
  (orbitHom_continuous d u i).congr (fun w => orbitHom_apply w u i)

/-- Family of conjugation maps on the ambient group. -/
def orbitFamily (u : Fˣ) (i : Bool) (z : Torus d) (x : SL(2, F)) := x⁻¹ * orbitRep z u i * x

theorem orbitFamily_continuous (d : F) (u : Fˣ) (i : Bool) :
    Continuous (fun p : Torus d × SL(2, F) => orbitFamily u i p.1 p.2) :=
  (continuous_snd.inv.mul ((orbitRep_continuous d u i).comp continuous_fst)).mul continuous_snd

private def recover (u : Fˣ) (p : F × SL(2, F)) : F × F :=
  ((u : F) * p.2.val 0 1 / p.1, -(u : F) * p.2.val 1 0 / p.1)

private theorem recover_scaled (hz : z.val.val.im ≠ 0) (u : Fˣ) (x : SL(2, F)) :
    recover u (z.val.val.im, x⁻¹ * scaled z u * x) =
      Prod.map (normForm d) (normForm d) (columns u x) := by
  simp only [recover, Matrix.SpecialLinearGroup.coe_mul, Matrix.SpecialLinearGroup.coe_inv]
  apply Prod.ext <;>
    simp [Matrix.adjugate_fin_two, Matrix.mul_apply, Fin.sum_univ_two, scaled, normForm, columns] <;>
    field_simp <;> ring

variable [ProperSpace F] [Fact (¬ IsSquare d)]

private theorem uniform_scaled (hz : z.val.val.im ≠ 0) (u : Fˣ) {C : Set (SL(2, F))}
    (hC : IsCompact C) : ∃ K : Set (SL(2, F)), IsCompact K ∧
      ∀ᶠ w in 𝓝 z, ∀ x : SL(2, F), x⁻¹ * scaled w u * x ∈ C → x ∈ K := by
  obtain ⟨B, hB, hb, hne⟩ := exists_compact_subset
    (isOpen_ne_fun (continuous_id : Continuous (id : F → F)) (continuous_const (y := (0 : F)))) hz
  have hr : ContinuousOn (recover u) (B ×ˢ C) := by
    have hn : ∀ p ∈ B ×ˢ C, p.1 ≠ 0 := fun _ hp => hne hp.1
    unfold recover
    exact ((show Continuous (fun p : F × SL(2, F) => (u : F) * p.2.val 0 1) by fun_prop).continuousOn.div
      continuous_fst.continuousOn hn).prodMk
      ((show Continuous (fun p : F × SL(2, F) => -(u : F) * p.2.val 1 0) by fun_prop).continuousOn.div
        continuous_fst.continuousOn hn)
  have hp := ((normForm_proper (d := d)).prodMap (normForm_proper (d := d))).comp (columns_proper u)
  refine ⟨_, hp.isCompact_preimage ((hB.prod hC).image_of_continuousOn hr), ?_⟩
  filter_upwards [(torus_im_continuous d).continuousAt (mem_interior_iff_mem_nhds.mp hb)] with w hw
  intro x hx
  exact ⟨(w.val.val.im, x⁻¹ * scaled w u * x), ⟨hw, hx⟩, recover_scaled (hne hw) u x⟩

theorem uniform_orbit_support (hz : z.val.val.im ≠ 0) (u : Fˣ) (i : Bool)
    (hc : HasCompactSupport f) : ∃ K : Set (SL(2, F)), IsCompact K ∧
      ∀ᶠ w in 𝓝 z, ∀ x ∉ K, f (orbitFamily u i w x) = 0 := by
  have he (w : Torus d) : orbitRep w u i = scaled w (if i then u else 1) := by
    cases i
    · ext j k
      fin_cases j <;> fin_cases k <;> simp [orbitRep, scaled, embed, matrix] <;> rfl
    · rfl
  obtain ⟨K, hK, h⟩ := uniform_scaled hz (if i then u else 1) hc
  refine ⟨K, hK, ?_⟩
  filter_upwards [h] with w hw
  intro x hx
  rw [orbitFamily, he]
  exact (notMem_tsupport_iff_eventuallyEq.mp (mt (hw x) hx)).eq_of_nhds

variable [MeasurableSpace (SL(2, F))] [BorelSpace (SL(2, F))] (μ : Measure (SL(2, F)))

theorem groupOrbit_continuousAt [IsFiniteMeasureOnCompacts μ] (hz : z.val.val.im ≠ 0)
    (u : Fˣ) (i : Bool) (hf : Continuous f) (hc : HasCompactSupport f) :
    ContinuousAt (fun w : Torus d => groupOrbit μ f (orbitRep w u i)) z := by
  obtain ⟨K, hK, h⟩ := uniform_orbit_support hz u i hc
  let U := {w : Torus d | ∀ x ∉ K, f (orbitFamily u i w x) = 0}
  have hU : U ∈ 𝓝 z := h
  have he := continuousOn_integral_of_compact_support (μ := μ) (s := U)
    (f := fun w x => f (orbitFamily u i w x)) hK
    (hf.comp (orbitFamily_continuous d u i)).continuousOn (fun _ x hw => hw x)
  exact he.continuousAt hU

omit [BorelSpace (SL(2, F))] in
theorem groupOrbit_eventually_eq (hz : z.val.val.im ≠ 0) (u : Fˣ) (i : Bool)
    (hf : IsLocallyConstant f) (hc : HasCompactSupport f) :
    ∀ᶠ w in 𝓝 z, groupOrbit μ f (orbitRep w u i) = groupOrbit μ f (orbitRep z u i) := by
  obtain ⟨K, hK, h⟩ := uniform_orbit_support hz u i hc
  have hq : ∀ᶠ w in 𝓝 z, ∀ x ∈ K, f (orbitFamily u i w x) = f (orbitFamily u i z x) := by
    apply hK.eventually_forall_of_forall_eventually
    intro x _
    have ha := (IsLocallyConstant.iff_eventually_eq f).mp hf (orbitFamily u i z x)
    have h₁ := (orbitFamily_continuous d u i).continuousAt (x := (z,x))
    have h₂ := (orbitFamily_continuous d u i).comp
      ((continuous_const (y := z)).prodMk
        (continuous_snd : Continuous (Prod.snd : Torus d × SL(2, F) → _)))
    filter_upwards [h₁.eventually ha, (h₂.continuousAt (x := (z,x))).eventually ha] with p hp hp'
    exact hp.trans hp'.symm
  filter_upwards [hq, h] with w hw hw'
  apply integral_congr_ae
  filter_upwards with x
  by_cases hx : x ∈ K
  · exact hw x hx
  · exact (hw' x hx).trans (h.self_of_nhds x hx).symm

end Langlands.Endoscopy.EllipticSL2
