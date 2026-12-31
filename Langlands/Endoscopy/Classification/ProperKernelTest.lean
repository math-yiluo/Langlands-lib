import Langlands.Endoscopy.Classification.ProperKernelRelations
import Langlands.Endoscopy.Classification.ProperInvolutionTrace
import Langlands.Endoscopy.Classification.ProperLevel

/-! # A single distribution detecting descent through the component map -/
noncomputable section
namespace Langlands.Endoscopy.Classification.PacketTable.Transfers.Operators
open Packet HarmonicAnalysis
open scoped Classical
set_option autoImplicit false
set_option maxHeartbeats 2200000
universe u v w i g r o a
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,max g r,o} K} {x : Key K}
    {D : B.Transfers.{u,v,w,i,g,max g r,o,a}} {R : D.Operators} {p : B.Presentation x}

/-- Compare the unit and at most one kernel word per added GL index. -/
def kernelDefect (R : D.Operators) (p : B.Presentation x) : Distribution (B.group x).X :=
  ∑ h ∈ p.kernelChecks, (R.wordDistribution p (kernelWord p 1) -
    R.wordDistribution p (kernelWord p h))

theorem Descent.kernel_word (d : R.Descent p) (h : p.componentHom.ker) :
    R.wordDistribution p (kernelWord p h) = R.wordDistribution p (kernelWord p 1) := by
  have eq (c : p.Class) : R.pairedOp p c h.val = R.pairedOp p c (1 : p.componentHom.ker).val :=
    d.constant c _ _ (h.property.trans (map_one _).symm)
  apply LinearMap.ext
  intro f
  rw [wordDistribution_apply,wordDistribution_apply]
  unfold value
  simp_rw [selfMap_eq_pairedOp,kernelWord_spec,eq]

theorem Descent.defect_zero (d : R.Descent p) : R.kernelDefect p = 0 := by
  exact Finset.sum_eq_zero fun h _ => sub_eq_zero.mpr (d.kernel_word h).symm

namespace ActionLaws
variable (d : R.ActionLaws p)

theorem checks_iff : (∀ h ∈ p.kernelChecks, ∀ j : (B.packet p.residual).Occ,
    d.kernelAction ((B.packet p.residual).toSupport j) h = 1) ↔ R.Descent p := by
  constructor
  · intro H
    refine ⟨d.unit,d.translates,d.extension,?_,d.residual⟩
    intro c
    let ρ := action (d.unit c) (d.translates c).choose_spec.1 (d.translates c).choose_spec.2
      (d.extension c)
    apply (p.kernelChecks_iff ρ).mp
    intro h hh
    obtain ⟨j,hj⟩ := c.property
    have e : (B.packet p.residual).toSupport j = c := Subtype.ext hj
    change d.kernelAction c h = 1
    rw [← e]
    exact H h hh j
  · intro D h _ j
    exact D.kernel _ h.val h.property

private theorem defect_apply_iff (f : B.S.Test (B.P x).group)
    (t : p.componentHom.ker → ℂ)
    (ht : ∀ h, R.value p (kernelWord p h) f =
      (↑(B.C.kind (B.P x).group).index : ℂ)⁻¹ * t h) :
    R.kernelDefect p f = 0 ↔ (∑ h ∈ p.kernelChecks, (t 1 - t h)) = 0 := by
  have nz : (↑(B.C.kind (B.P x).group).index : ℂ)⁻¹ ≠ 0 := by
    cases B.C.kind (B.P x).group <;> norm_num [ECR.Kind.index]
  refine Iff.trans ?_ (mul_eq_zero_iff_left nz)
  apply iff_of_eq
  apply congrArg (· = (0 : ℂ))
  rw [kernelDefect, LinearMap.sum_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun h _ => ?_
  rw [LinearMap.sub_apply, wordDistribution_apply, wordDistribution_apply, ht, ht, mul_sub]

private theorem indicator_iff_at_depth (G : LocalGroup.{g})
    {H : Type u} [Group H] {J : Type i} [Fintype J]
    {I : Type w} (q : J → I)
    {V : I → Type v} [ac : ∀ j, AddCommGroup (V j)] [mod : ∀ j, Module ℂ (V j)]
    (ρ : ∀ j, Representation ℂ G.X (V j)) (adm : ∀ j, IsAdmissible (ρ j))
    (τ : ∀ j, Representation ℂ H (V j)) (hc : ∀ j h y v, ρ j y (τ j h v) = τ j h (ρ j y v))
    (s : Finset H) (hs : ∀ h ∈ s, h * h = 1)
    (D : Distribution G.X) (P : Prop)
    (test : ∀ f (t : H → ℂ),
      (∀ h, t h = ∑ j, BaseChange.twistedDistribution G.haar (ρ (q j)) (adm (q j)) (τ (q j) h) f) →
      (D f = 0 ↔ (∑ h ∈ s, (t 1 - t h)) = 0))
    (detect : (∀ h ∈ s, ∀ j v, τ (q j) h v = v) → P) (zero : P → D = 0)
    (U : OpenSubgroup G.X) :
    ∃ K : OpenSubgroup G.X, K ≤ U ∧ IsCompact (K : Set G.X) ∧
      ∀ (L : OpenSubgroup G.X) (hL : IsCompact (L : Set G.X)), L ≤ K →
        (D (G.indicator L hL) = 0 ↔ P) := by
  obtain ⟨K,hk,hK,t⟩ := CompactDetection.total_iff_at_depth G.haar (V := fun j => V (q j))
    (fun j => ρ (q j)) (fun j => adm (q j)) (fun j => τ (q j)) (fun j => hc (q j)) s hs U
  refine ⟨K,hk,hK,fun L hL hi => ?_⟩
  constructor
  · intro he
    have van := (test _ (CompactDetection.total G.haar (V := fun j => V (q j))
      (fun j => ρ (q j)) (fun j => adm (q j)) (fun j => τ (q j)) L hL) fun _ => rfl).mp he
    exact detect fun h hh j v => LinearMap.congr_fun ((t L hL hi).mp van h hh j) v
  · intro hp
    rw [zero hp,LinearMap.zero_apply]

include d in
/-- A single mass-one test suffices at all sufficiently small compact open subgroups. -/
theorem descent_at_depth (U : OpenSubgroup (B.group x).X) :
    ∃ V : OpenSubgroup (B.group x).X, V ≤ U ∧ IsCompact (V : Set (B.group x).X) ∧
      ∀ (L : OpenSubgroup (B.group x).X) (hL : IsCompact (L : Set (B.group x).X)), L ≤ V →
        (R.kernelDefect p ((B.group x).indicator L hL) = 0 ↔ R.Descent p) := by
  refine indicator_iff_at_depth (B.group x)
    (J := (B.packet p.residual).Occ) (H := p.componentHom.ker)
    (I := p.Class) (B.packet p.residual).toSupport (V := R.Space p)
    (ac := fun c => inferInstanceAs (AddCommGroup (R.Space p c)))
    (mod := fun c => inferInstanceAs (Module ℂ (R.Space p c)))
    (R.ind p) (R.adm p) d.kernelAction d.commutes p.kernelChecks p.kernelChecks_sq
    (R.kernelDefect p) (R.Descent p) ?_ ?_ Descent.defect_zero U
  · intro f t ht
    refine defect_apply_iff (R := R) (p := p) f t ?_
    intro h
    rw [ht h]
    exact d.trace_word h (kernelWord p h) (kernelWord_spec p h) f
  · intro he
    apply d.checks_iff.mp
    intro h hh j
    exact LinearMap.ext (he h hh j)

include d in
theorem descent_iff_indicators (U : OpenSubgroup (B.group x).X) : R.Descent p ↔
    ∀ (L : OpenSubgroup (B.group x).X) (hL : IsCompact (L : Set (B.group x).X)), L ≤ U →
      R.kernelDefect p ((B.group x).indicator L hL) = 0 := by
  constructor
  · intro D L hL _
    rw [D.defect_zero,LinearMap.zero_apply]
  intro h
  obtain ⟨V,hv,hV,t⟩ := d.descent_at_depth U
  exact (t V hV le_rfl).mp (h V hV hv)

include d in
theorem descent_iff_defect : R.Descent p ↔ R.kernelDefect p = 0 := by
  refine ⟨Descent.defect_zero,fun h => (d.descent_iff_indicators (B.group x).identity).mpr ?_⟩
  intro L hL _
  rw [h,LinearMap.zero_apply]

end ActionLaws
end Langlands.Endoscopy.Classification.PacketTable.Transfers.Operators
