import Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction

/-! Proper endoscopic sums with fixed transfer support. -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 3500
set_option maxHeartbeats 1500000

open scoped Classical Topology
open Filter Langlands.Global Langlands.Endoscopy.Global

namespace Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction.Diagram

universe w u
variable {F : Type} [Field F] [NumberField F] {ι : Type u} (A : Diagram.{w,u} F ι)

/-- Only finitely many proper classes have nonzero image in the transfer quotient. -/
theorem finite_transfer (i : ι) (x : (A.site i).Test) :
    {c | (A.link i c).valid.transferMap x ≠ 0}.Finite := by
  obtain ⟨V, hv, hd, hx⟩ := A.support i x
  let := A.finite F (A.site i).S V hv hd
  refine Set.Finite.of_injOn (f := Subtype.val) ?_ Subtype.val_injective.injOn
    (Set.finite_range (Setting.EellOutside.toEell (S := (A.site i).S) (V := V)))
  exact fun c hc => Classical.byContradiction fun h => hc (hx c h)

/-- A single finite set independent of all forms on the auxiliary groups. -/
def active (i : ι) (x : (A.site i).Test) : Finset (ProperClass (A.site i).S) :=
  (A.finite_transfer i x).toFinset

@[simp] theorem mem_active (i : ι) (x : (A.site i).Test) (c : ProperClass (A.site i).S) :
    c ∈ A.active i x ↔ (A.link i c).valid.transferMap x ≠ 0 :=
  Set.Finite.mem_toFinset _

abbrev ChildForms (i : ι) := ∀ c, (A.site (A.next i c)).Test →ₗ[ℂ] ℂ

def term (i : ι) (s : A.ChildForms i) (x : (A.site i).Test) (c : ProperClass (A.site i).S) : ℂ :=
  ((A.site i).S.iota c.val : ℂ) * s c ((A.link i c).valid.representative x)

theorem term_zero (i : ι) (s : A.ChildForms i) (x : (A.site i).Test)
    (c : ProperClass (A.site i).S) (hc : c ∉ A.active i x) : A.term i s x c = 0 := by
  rw [A.mem_active, not_ne_iff] at hc
  rw [term, (A.link i c).valid.representative_zero hc, map_zero, mul_zero]

theorem term_summable (i : ι) (s : A.ChildForms i) (x : (A.site i).Test) :
    Summable (A.term i s x) := by
  apply summable_of_hasFiniteSupport
  refine (A.active i x).finite_toSet.subset ?_
  exact fun c hc => Classical.byContradiction fun h => hc (A.term_zero i s x c h)

/-- Assemble the proper terms with their elliptic weights. Radius and label
restrictions are made in the forms before assembly. -/
def combine (i : ι) (s : A.ChildForms i) : (A.site i).Test →ₗ[ℂ] ℂ where
  toFun x := ∑' c, A.term i s x c
  map_add' x y := by
    rw [← (A.term_summable i s x).tsum_add (A.term_summable i s y)]
    exact tsum_congr fun c => by simp only [term, map_add, mul_add]
  map_smul' a x := by
    change _ = a * _
    rw [← tsum_mul_left]
    refine tsum_congr fun c => ?_
    rw [term, term, map_smul, map_smul, smul_eq_mul, mul_left_comm]

theorem combine_apply (i : ι) (s : A.ChildForms i) (x : (A.site i).Test) :
    A.combine i s x = ∑ c ∈ A.active i x, A.term i s x c :=
  tsum_eq_sum (A.term_zero i s x)

theorem proper_eq_combine (i : ι) (t : ℝ) : A.proper i t =
    A.combine i (fun c => A.residual (A.next i c) (t + (A.link i c).shift)) := rfl

/-- Summation over a parameter can be interchanged with assembly pointwise. -/
theorem combine_hasSum (i : ι) {Ω : Type*} (s : Ω → A.ChildForms i) (b : A.ChildForms i)
    (x : (A.site i).Test) (h : ∀ c ∈ A.active i x,
      HasSum (fun ω => s ω c ((A.link i c).valid.representative x))
        (b c ((A.link i c).valid.representative x))) :
    HasSum (fun ω => A.combine i (s ω) x) (A.combine i b x) := by
  simp only [combine_apply]
  exact hasSum_sum fun c hc => (h c hc).mul_left ((A.site i).S.iota c.val : ℂ)

/-- Limits can be checked on the nonzero transfers of the given test. -/
theorem tendsto_combine (i : ι) {β : Type*} {l : Filter β} (s : β → A.ChildForms i)
    (b : A.ChildForms i) (x : (A.site i).Test) (h : ∀ c ∈ A.active i x,
      Tendsto (fun n => s n c ((A.link i c).valid.representative x)) l
        (𝓝 (b c ((A.link i c).valid.representative x)))) :
    Tendsto (fun n => A.combine i (s n) x) l (𝓝 (A.combine i b x)) := by
  simp only [combine_apply]
  exact tendsto_finsetSum _ fun c hc => tendsto_const_nhds.mul (h c hc)

end Langlands.Stabilization.Ordinary.Spectral.DiscreteInduction.Diagram
