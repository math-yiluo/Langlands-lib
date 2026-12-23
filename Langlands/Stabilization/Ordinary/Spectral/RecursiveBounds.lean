import Langlands.Stabilization.Ordinary.Spectral.RecursiveMultiplier
import Langlands.Stabilization.Ordinary.Spectral.SliceRegrouping

/-! # Real strip bounds through proper transfers -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 800000

open scoped Classical NNReal
open Langlands.Global Langlands.GroupScheme Langlands.Endoscopy.Global
open Langlands.TraceFormula.Ordinary Langlands.Stabilization.Geometric

namespace Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction.Diagram.Parameters

open AdelicDiscrete DiscretePowers

universe w u v z
variable {F : Type} [Field F] [NumberField F] {ι : Type u} {A : Diagram.{w,u} F ι}
  (P : Parameters.{w,u,v} A) {Λ : Type z}

/-- A nonzero ordinary slice requires an actual nonzero character evaluation
of the given label. -/
theorem trace_witness (i : ι) (p : P.Ω i → Λ) (ω : Λ) (t : ℝ) (x : (A.site i).Test)
    (h : P.traceSlice i p ω t x ≠ 0) :
    ∃ π : (A.site i).data.Support t, label (fun j => p ∘ P.coord i j) π = ω ∧
      character (A.site i).data ((A.site i).data.tag π) x ≠ 0 := by
  by_contra! hn
  apply h
  change selectedValue (A.site i).data t (fibre (fun j => p ∘ P.coord i j) ω) x = 0
  unfold selectedValue
  refine (tsum_congr (g := fun _ => (0 : ℂ)) ?_).trans tsum_zero
  intro π
  rw [hn π.val ((mem_fibre _ π.val ω).mp π.property), mul_zero]

variable (size : ∀ j, P.Ω j → ℝ)

/-- Common bound on the three discrete distributions at all radii. -/
def Supported (i : ι) (r : ℝ) (x : (A.site i).Test) : Prop :=
  ∀ t ω, r < size i ω → P.traceSlice i id ω t x = 0 ∧
    P.residualSlice i id ω t x = 0 ∧ P.endoscopicSlice i id ω t x = 0

/-- Propagate the ordinary character bound. Only the finitely many active
transfers of each original test enter the induction. -/
theorem supported_of_character
    (hpush : ∀ j c r, ∃ R, ∀ ν, size (A.next j c) ν ≤ r → size j (P.push j c ν) ≤ R)
    (hchar : ∀ j (a : (A.site j).Test), ∃ r : ℝ, ∀ t (π : (A.site j).data.Support t),
      character (A.site j).data ((A.site j).data.tag π) a ≠ 0 → size j (label (P.coord j) π) ≤ r)
    (i : ι) (x : (A.site i).Test) : ∃ r : ℝ, 0 ≤ r ∧ P.Supported size i r x := by
  induction i using (measure A.rank).wf.induction with
  | h i ih =>
    obtain ⟨r, hr⟩ := hchar i x
    have hchild (c : ProperClass (A.site i).S) : ∃ R : ℝ, ∀ t ω, R < size i ω →
        P.residualSlice (A.next i c) (id ∘ P.push i c) ω t
          ((A.link i c).valid.representative x) = 0 := by
      let f := (A.link i c).valid.representative x
      obtain ⟨u, _, hu⟩ := ih (A.next i c) (A.decrease i c) f
      obtain ⟨R, hR⟩ := hpush i c u
      refine ⟨R, fun t ω hω => ?_⟩
      have hsum := P.residualSlice_fibre (A.next i c) id (P.push i c) ω t f
      refine hsum.unique (hasSum_zero.congr_fun ?_)
      intro ν
      apply (hu t ν.val ?_).2.1
      exact lt_of_not_ge fun h => hω.not_ge (ν.property ▸ hR ν.val h)
    choose R hR using hchild
    obtain ⟨m, hm⟩ := ((A.active i x).finite_toSet.image R).bddAbove
    let B := max (max 0 r) m
    refine ⟨B, (le_max_left 0 r).trans (le_max_left _ _), ?_⟩
    intro t ω hbad
    have htr : P.traceSlice i id ω t x = 0 := by
      by_contra hn
      obtain ⟨π, rfl, hπ⟩ := P.trace_witness i id ω t x hn
      exact hbad.not_ge ((hr t π hπ).trans ((le_max_right _ _).trans (le_max_left _ _)))
    have hpr : P.properSlice i id ω t x = 0 := by
      rw [properSlice, combine_apply]
      apply Finset.sum_eq_zero
      intro c hc
      have hle : R c ≤ B := (show R c ≤ m from hm ⟨c, hc, rfl⟩).trans (le_max_right _ _)
      rw [term, hR c _ ω (lt_of_le_of_lt hle hbad), mul_zero]
    have hrs : P.residualSlice i id ω t x = 0 := by
      rw [P.residualSlice_eq, LinearMap.sub_apply, htr, hpr, sub_zero]
    refine ⟨htr, hrs, ?_⟩
    by_cases hq : (A.site i).S.G.toMultipleGroup.IsQuasiSplit
    · rw [P.endoscopicSlice_quasi i hq, htr]
    · rw [endoscopicSlice, ite_eq_right hq, add_zero, hpr]

variable {P size} {i : ι} {r : ℝ} {x : (A.site i).Test}
  {V W : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [Group W]
  {ρ : W →* V ≃ₗᵢ[ℝ] V} (Z : Representatives ρ (P.Ω i))

theorem Supported.residual (h : P.Supported size i r x)
    (hz : ∀ κ, ‖Complex.reCLM.comp (Z.z κ)‖ ≤ size i κ)
    (t : ℝ) (κ : P.Ω i) (hk : P.residualSlice i id κ t x ≠ 0) (v : V) :
    (Z.z κ v).re ≤ r * ‖v‖ := by
  have hh := le_of_not_gt fun ht => hk (h t κ ht).2.1
  exact (le_abs_self _).trans (((Complex.reCLM.comp (Z.z κ)).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right ((hz κ).trans hh) (norm_nonneg _)))

theorem Supported.difference (h : P.Supported size i r x)
    (hz : ∀ κ, ‖Complex.reCLM.comp (Z.z κ)‖ ≤ size i κ)
    (t : ℝ) (κ : P.Ω i) (hk : P.endoscopicSlice i id κ t x - P.traceSlice i id κ t x ≠ 0)
    (v : V) : (Z.z κ v).re ≤ r * ‖v‖ := by
  have hh : size i κ ≤ r := by
    by_contra! ht
    obtain ⟨ht₁, _, ht₂⟩ := h t κ ht
    exact hk (by rw [ht₁, ht₂, sub_zero])
  exact (le_abs_self _).trans (((Complex.reCLM.comp (Z.z κ)).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right ((hz κ).trans hh) (norm_nonneg _)))

end Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction.Diagram.Parameters
