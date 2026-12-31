import Langlands.Stabilization.Local.WeightedPadic.RankOneFraction
import Langlands.Stabilization.Local.SpectralMeasureProof
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup
import Mathlib.LinearAlgebra.Basis.Submodule
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # The frequencies of the height lattice along a wall -/

noncomputable section
open Classical Filter Topology

namespace Langlands.Stabilization.Local.WeightedPadic.Wall
open Spectral

variable {E : Type*} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]

omit [FiniteDimensional ℝ V] in
theorem generator (e : E ≃ₗ[ℝ] V) (h : FullLattice Λ) (v : V) :
    ∃ x : Λ, ∀ y : Λ, (∃ c : ℝ, e y.val = c • v) ↔ ∃ n : ℤ, n • x = y := by
  by_cases hv : v = 0
  · subst v
    refine ⟨0, fun y => ?_⟩
    simp
    exact eq_comm
  obtain ⟨n,b,rfl⟩ := h
  let L := Submodule.span ℤ (Set.range b)
  let G := (Submodule.span ℝ {v}).toAddSubgroup.comap
    (e.toLinearMap.toAddMonoidHom.comp L.toAddSubgroup.subtype)
  have hG (y : L.toAddSubgroup) : y ∈ G ↔ ∃ c : ℝ, e y.val = c • v := by
    change e y.val ∈ Submodule.span ℝ {v} ↔ _
    rw [Submodule.mem_span_singleton]
    exact exists_congr fun _ => eq_comm
  obtain ⟨i, hi⟩ : ∃ i, b.repr (e.symm v) i ≠ 0 := by
    by_contra! hz
    have h0 : b.repr (e.symm v) = 0 := Finsupp.ext hz
    exact hv (by simpa using h0)
  let f : G →+ ℤ := ((b.restrictScalars ℤ).coord i).toAddMonoidHom.comp G.subtype
  have hf (x : G) : (f x : ℝ) = b.repr x.val.val i := b.restrictScalars_repr_apply ℤ x.val i
  have hinj : Function.Injective f := by
    intro x y hxy
    obtain ⟨c,hc⟩ := (hG x.val).mp x.property
    obtain ⟨d,hd⟩ := (hG y.val).mp y.property
    have he := congrArg (fun n : ℤ => (n : ℝ)) hxy
    rw [hf, hf, ← e.symm_apply_apply x.val.val, hc, ← e.symm_apply_apply y.val.val, hd,
      map_smul, map_smul, map_smul, map_smul, Finsupp.smul_apply, Finsupp.smul_apply,
      smul_eq_mul, smul_eq_mul] at he
    have hcd := mul_right_cancel₀ hi he
    exact Subtype.ext (Subtype.ext (e.injective (hc.trans (hcd ▸ hd.symm))))
  let : IsAddCyclic G := isAddCyclic_of_injective f hinj
  obtain ⟨x,hx⟩ := IsAddCyclic.exists_generator (α := G)
  refine ⟨x.val, fun y => ?_⟩
  rw [← hG]
  constructor
  · intro hy
    obtain ⟨k,hk⟩ := hx ⟨y,hy⟩
    exact ⟨k, congrArg Subtype.val hk⟩
  · rintro ⟨k,rfl⟩
    exact G.zsmul_mem x.property k

/-- The real displacement space parallel to the wall. -/
abbrev Tangent (v : V) := LinearMap.ker (ContinuousLinearMap.apply ℝ ℝ v).toLinearMap

def frequency (e : E ≃ₗ[ℝ] V) (v : V) (x : Λ) (l : Tangent v) : ℂ :=
  Complex.exp ((l.val (e x.val) : ℂ) * Complex.I)

variable (e : E ≃ₗ[ℝ] V) (v : V)

omit [FiniteDimensional ℝ V] in
theorem frequency_add (x : Λ) (l l' : Tangent v) :
    frequency e v x (l + l') = frequency e v x l * frequency e v x l' := by
  simp [frequency, add_mul, Complex.exp_add]

omit [FiniteDimensional ℝ V] in
theorem frequency_analytic (x : Λ) (l : Tangent v) : AnalyticAt ℝ (frequency e v x) l := by
  let f : Tangent v →L[ℝ] ℝ := (ContinuousLinearMap.apply ℝ ℝ (e x.val)).comp (Tangent v).subtypeL
  let g : Tangent v →L[ℝ] ℂ := Complex.ofRealCLM.comp f
  have hf := ContinuousLinearMap.analyticAt (𝕜 := ℝ) (E := Tangent v) (F := ℂ) g l
  have ha : AnalyticAt ℝ (fun t => g t * Complex.I) l :=
    hf.mul analyticAt_const
  exact (analyticAt_cexp.restrictScalars (𝕜 := ℝ)).comp ha

theorem same_line {x y : Λ} (h : frequency e v x = frequency e v y) :
    ∃ c : ℝ, e (x - y : Λ).val = c • v := by
  suffices he : e (x - y : Λ).val ∈ Submodule.span ℝ {v} by
    obtain ⟨c,hc⟩ := Submodule.mem_span_singleton.mp he
    exact ⟨c,hc.symm⟩
  by_contra hn
  obtain ⟨f,hf,hv⟩ := Submodule.exists_dual_map_eq_bot_of_notMem hn inferInstance
  have hfv : f v = 0 := by
    have : f v ∈ (Submodule.span ℝ {v}).map f := ⟨v,Submodule.mem_span_singleton_self _,rfl⟩
    rwa [hv, Submodule.mem_bot] at this
  let a := Real.pi / f (e (x - y : Λ).val)
  let l : Tangent v := ⟨a • f.toContinuousLinearMap, by
    change a • f v = 0
    rw [hfv, smul_zero]⟩
  have he := congrFun h l
  have hc : l.val (e x.val) - l.val (e y.val) = Real.pi := by
    rw [← map_sub, ← map_sub]
    change a * f (e (x - y : Λ).val) = _
    exact div_mul_cancel₀ _ hf
  have he' : Complex.exp ((↑(l.val (e x.val)) - ↑(l.val (e y.val))) * Complex.I) = 1 := by
    rw [sub_mul, Complex.exp_sub, div_eq_one_iff_eq (Complex.exp_ne_zero _)]
    exact he
  rw [← Complex.ofReal_sub, hc, Complex.exp_pi_mul_I] at he'
  norm_num at he'

end Langlands.Stabilization.Local.WeightedPadic.Wall
