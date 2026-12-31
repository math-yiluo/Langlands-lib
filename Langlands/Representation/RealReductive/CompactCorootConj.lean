import Langlands.Representation.RealReductive.CorootNorm
import Langlands.Representation.RealReductive.VoganCompactFlag

/-! # Compact conjugation of normalized coroots -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.VoganLieResolution
open Langlands.Algebra.HarishChandra Zuckerman
open scoped ComplexConjugate
universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {H : LieSubalgebra ℂ R.kAlgebra} (hH : IsSplitCartan H)
  (hb : ∀ t : H, compactConj R t ∈ H)

include hb in
private theorem compactConj_root (i : ReflectionRoot H) (t : H) :
    conj (i.root ⟨compactConj R t,hb t⟩) = -i.root t := by
  obtain ⟨e,f₀,he,_,hef⟩ := i.bracket
  have hne : e ≠ 0 := by
    intro hz
    have hx : i.coroot = 0 := Subtype.ext (by simpa [hz] using hef.symm)
    exact two_ne_zero (i.two.symm.trans (by simp [hx]))
  have he' : e.val ≠ 0 := fun h => hne (Subtype.ext h)
  have h (x : H) : ⁅(x : R.kAlgebra),e⁆ = i.root x • e :=
    (LieModule.mem_weightSpace _ _).mp he x
  have ha : ⁅t.val.val,e.val⁆ = i.root t • e.val := congrArg Subtype.val (h t)
  let s : H := ⟨compactConj R t,hb t⟩
  have hc : ⁅t.val,compactConj R e⁆ = conj (i.root s) • compactConj R e := by
    have hh := congrArg (compactConj R) (h s)
    rw [compactConj_bracket, map_smulₛₗ] at hh
    dsimp [s] at hh
    rw [compactConj_involutive] at hh
    exact hh
  let f := (compactConj R e).val
  have hf : ⁅t.val.val,f⁆ = conj (i.root s) • f := congrArg Subtype.val hc
  have hpair : R.complexTraceForm e.val f ≠ 0 := by
    rw [show f = -R.complexDagger e.val from compactConj_val R e, map_neg]
    exact neg_ne_zero.mpr (R.complexTraceForm_complexDagger_ne_zero he')
  have heq := R.complexTraceForm_lie_cyclic e.val t.val.val f
  rw [← lie_skew e.val t.val.val, ha, hf, map_neg, LinearMap.neg_apply, map_smul,
    LinearMap.smul_apply, map_smul, smul_eq_mul, smul_eq_mul, ← neg_mul] at heq
  exact (mul_right_cancel₀ hpair heq).symm

include hH hb in
/-- Compact conjugation negates the normalized coroot of each root. -/
theorem compactConj_coroot (i : ReflectionRoot H) :
    compactConj R i.coroot.val = -i.coroot.val := by
  let x : H := ⟨compactConj R i.coroot,hb i.coroot⟩
  have hx : i.root (-x) = 2 := by
    have h := compactConj_root R hb i i.coroot
    change conj (i.root x) = -i.root i.coroot at h
    have hh := congrArg conj h
    simpa [i.two,neg_eq_iff_eq_neg, map_ofNat] using hh
  have hbr : ∃ e f : R.kAlgebra, e ∈ LieModule.weightSpace R.kAlgebra ⇑i.root ∧
      f ∈ LieModule.weightSpace R.kAlgebra (-⇑i.root) ∧ ⁅e,f⁆ = ((-x : H) : R.kAlgebra) := by
    obtain ⟨e,f,he,hf,hef⟩ := i.bracket
    rw [LieModule.mem_weightSpace] at he hf
    refine ⟨compactConj R f,compactConj R e,?_,?_,?_⟩
    · rw [LieModule.mem_weightSpace]
      intro t
      have h := congrArg (compactConj R) (hf ⟨compactConj R t,hb t⟩)
      change compactConj R ⁅compactConj R t,f⁆ =
        compactConj R (-i.root ⟨compactConj R t,hb t⟩ • f) at h
      rw [compactConj_bracket,compactConj_involutive,map_smulₛₗ,map_neg,
        compactConj_root R hb,neg_neg] at h
      exact h
    · rw [LieModule.mem_weightSpace]
      intro t
      have h := congrArg (compactConj R) (he ⟨compactConj R t,hb t⟩)
      change compactConj R ⁅compactConj R t,e⁆ =
        compactConj R (i.root ⟨compactConj R t,hb t⟩ • e) at h
      rw [compactConj_bracket,compactConj_involutive,map_smulₛₗ,compactConj_root R hb] at h
      exact h
    · rw [← lie_skew,← compactConj_bracket,hef]; rfl
  let j : ReflectionRoot H := ⟨i.root,-x,hx,hbr⟩
  have h : -x = i.coroot := congrArg ReflectionRoot.coroot
    (ReflectionRoot.root_injective hH (show j.root = i.root from rfl))
  exact congrArg Subtype.val (neg_eq_iff_eq_neg.mp h)

include hb in
theorem compactConj_corootDirection (μ : Module.Dual ℂ H) :
    compactConj R (corootDirection hH μ).val = -(corootDirection hH μ).val := by
  let := ReflectionRoot.finite hH
  let := Fintype.ofFinite (ReflectionRoot H)
  unfold corootDirection
  change compactConj R (H.subtype _) = -H.subtype _
  rw [map_sum,map_sum,← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul,map_smulₛₗ]
  change conj ((μ i.coroot).re : ℂ) • compactConj R i.coroot.val =
    -(((μ i.coroot).re : ℂ) • i.coroot.val)
  rw [Complex.conj_ofReal,compactConj_coroot R hH hb,smul_neg]

end Langlands.RealReductive.VoganLieResolution
