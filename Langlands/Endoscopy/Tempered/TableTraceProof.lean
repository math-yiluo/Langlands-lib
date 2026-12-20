import Langlands.Endoscopy.Tempered.TableTraceStatement

/-! # Computing the three traces by occurrence -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification HarmonicAnalysis

universe u v w i g r o a f h d p n b t y

/-- Expand the trace across possibly different universes for the resolved
space and the individual occurrence spaces. -/
theorem OccurrenceAction.trace_eq {F : Type f} {J : Type b} [Fintype J]
    {Z : J → Type t} [∀ j, AddCommGroup (Z j)] [∀ j, Module ℂ (Z j)]
    {D : ∀ j, Module.End ℂ (Z j)} {weight : J → ℂ}
    {integrated : ∀ j, F → finiteRankEnd (Z j)} {value : F → ℂ}
    (M : OccurrenceAction.{f,b,t,y} D weight integrated value) (f : F) :
    value f = ∑ j, weight j * FiniteRankEnd.trace
      ⟨(integrated j f).val.comp (D j), (integrated j f).property.comp_right (D j)⟩ := by
  obtain ⟨T, he, ht⟩ := M.trace f
  let S (j : J) : finiteRankEnd M.V :=
    ⟨M.inc j ∘ₗ (M.proj j ∘ₗ T.val), (T.property.comp_left (M.proj j)).comp_left (M.inc j)⟩
  have hsum : ∑ j, S j = T := by
    apply Subtype.ext
    rw [Submodule.coe_sum]
    ext x
    rw [LinearMap.sum_apply]
    have hr := LinearMap.congr_fun M.resolve (T.val x)
    rw [LinearMap.sum_apply] at hr
    exact hr
  rw [← ht, ← hsum, map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  refine (FiniteRankEnd.trace_comp_of_hasNoetherianRange (M.proj j ∘ₗ T.val)
    (T.property.comp_left (M.proj j)) (M.inc j)).trans ?_
  rw [← FiniteRankEnd.trace_comp_of_hasNoetherianRange (integrated j f).val
    (integrated j f).property (D j), ← smul_eq_mul, ← map_smul]
  apply congrArg FiniteRankEnd.trace
  apply Subtype.ext
  apply LinearMap.ext
  intro x
  change M.proj j (T.val (M.inc j x)) = weight j • D j ((integrated j f).val x)
  rw [he, LinearMap.comp_apply, M.acts, M.diagonal]

private theorem factorTrace {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {P : ECR.Parameter.{u,v,w,i} B.C}
    {π : ECR.Spectrum.PacketAt.{u,v,w,i,g,max g (r+1),o} B.S P}
    {value : B.S.ConnectedTest P.group → ℂ}
    (M : TablePlace.FactorModel.{u,v,w,i,g,r,o,d} B P π value) (f : B.S.ConnectedTest P.group) :
    value f = B.S.connectedValue P π f := by
  rw [M.trace_eq, ECR.Spectrum.connectedValue, ECR.Spectrum.distribution, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc]
  rfl

set_option maxHeartbeats 600000 in
theorem tableTrace : TableTraceStatement.{u,v,w,i,g,r,o,a,f,h,d,p,n} := by
  intro P F C φ M
  have hop : P.OperatorTests C φ := by
    intro f
    refine (M.trace_eq f).trans ?_
    exact (Finset.mul_sum _ _ _).symm
  refine ⟨hop, ?_⟩
  intro ψ pos neg hp hn hprod hm
  refine ⟨φ, ψ, hop, ?_, hm⟩
  intro h
  exact (hprod h).trans (congrArg₂ (· * ·) (factorTrace hp h.1) (factorTrace hn h.2))

end Langlands.Endoscopy.Tempered
