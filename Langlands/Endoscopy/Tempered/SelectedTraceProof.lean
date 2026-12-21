import Langlands.Endoscopy.Tempered.SelectedTraceStatement
import Langlands.Endoscopy.Tempered.SimultaneousTraceProof
import Langlands.Endoscopy.Tempered.TableTraceProof
import Langlands.Endoscopy.Tempered.TableOperatorDetectionProof

/-! # Counting the connected occurrences on both sides -/

noncomputable section
open scoped Classical
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open MeasureTheory HarmonicAnalysis Simultaneous TablePlace BaseChange

universe u v w i g r o a j y t x c G V f h b l d z p

private theorem group_sum {I : Type z} [Fintype I] {Z : Type l} [Fintype Z]
    (tag : I → Z) (coeff : I → ℂ) (weight : Z → ℂ) (m : ℕ)
    (hg : ∀ a, (∑ j, if tag j = a then coeff j else 0) = (m : ℂ) * weight a)
    (v : Z → ℂ) :
    ∑ j, coeff j * v (tag j) = (m : ℂ) * ∑ a, weight a * v a := by
  rw [Finset.mul_sum]
  simp_rw [← mul_assoc, ← hg, Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ (α := Z))]
  refine Finset.sum_congr rfl fun j _ => ?_
  simp [ite_mul]

private theorem stable_value {P : TablePlace.{u,v,w,i,g,r,o,a}}
    {H : Type b} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H]
    [MeasurableSpace H] [BorelSpace H] {ν : Measure H} [ν.IsHaarMeasure]
    {Z : Type l} [Fintype Z] {σ : CharacterFamily.{b,l,d} H Z} {weight : Z → ℂ}
    {m : ℕ} {value : SchwartzBruhat H → ℂ} (S : P.StableBlocks.{u,v,w,i,g,r,o,a,b,l,d,z,p}
      ν σ weight m value) (h : SchwartzBruhat H) :
    value h = scale P.targetIndex m * σ.weighted ν weight h := by
  rw [S.model.trace_eq, scale, mul_assoc, CharacterFamily.weighted, LinearMap.sum_apply]
  simp only [LinearMap.smul_apply, smul_eq_mul]
  rw [← group_sum S.tag S.coeff weight m S.grouped
    (fun a => Character.distribution ν (σ.rep a) (σ.adm a) h), Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [mul_assoc]
  rfl

private theorem operator_value {P : TablePlace.{u,v,w,i,g,r,o,a}}
    {X : Type x} {N : Lifts.{x,c} X} {F : Type f} {D : Place.{x,c,G,V,f,h} N F} {k : X}
    {φ : SchwartzBruhat P.H → F} (B : P.BlocksAt D k φ) : P.OperatorTests (D.pair k) φ := by
  obtain ⟨inc, proj, hr, hd, ha⟩ := B
  let M := localModel D k
  let L : P.OperatorModel.{u,v,w,i,g,r,o,a,f,h,V} (D.pair k) φ :=
    ⟨M.V, inc, proj, hr, M.R, hd, fun f => M.action (φ f), ha,
      fun f => (M.hasFiniteTrace (φ f)).1⟩
  exact (tableTrace.{u,v,w,i,g,r,o,a,f,h,V,r,r} P (D.pair k) φ L).1

private theorem index_ne_zero (K : ECR.Kind) : (K.index : ℂ) ≠ 0 := by
  cases K <;> norm_num [ECR.Kind.index]

/-- Compute both connected traces with their index factors and transport a matching scalar
to the scaled and unscaled families. -/
theorem selectedTrace : SelectedTraceStatement.{u,v,w,i,g,r,o,a,j,y,t,x,c,G,V,f,h,b,l,d,z,p} := by
  intro P _ _ X N F D k φ hφ ε hε hc J _ _ W _ _ Y hY T S n hn hcount
    H _ _ _ _ _ _ _ _ ν _ Z _ σ weight ψ m hm hψ op st A B
  have hb : B ≠ 0 := by
    dsimp only [B, scale, targetIndex]
    rw [Nat.cast_mul]
    exact mul_ne_zero (inv_ne_zero (mul_ne_zero (index_ne_zero _) (index_ne_zero _)))
      (Nat.cast_ne_zero.mpr hm)
  have hops : ∀ f, (D.pair k).op (φ f) = A * op f := by
    intro f
    have he := (tableOperatorDetection.{u,v,w,i,g,r,o,a,j,y,t,0,0}
      P.R P.p P.z P.haar rfl ε P.c hε hc Y hY T S).1 f
    rw [operator_value hφ f, he.1, he.2]
    simp only [A, scale, sourceIndex, op, operatorSum, hcount, LinearMap.sum_apply,
      Representation.IntertwiningMap.toLinearMap_smul, twistedDistribution_smul,
      LinearMap.smul_apply, smul_eq_mul, mul_assoc, Finset.mul_sum]
  have hst : ∀ h, (D.pair k).stable (ψ h) = B * st h := stable_value hψ.some
  refine ⟨mul_ne_zero (inv_ne_zero (index_ne_zero _)) (Nat.cast_ne_zero.mpr hn), hb,
    hops, hst, ?_⟩
  intro matchTest hmatch e he
  have h : ∀ f h, matchTest f h → B * st h = e * (A * op f) := by
    intro f h hfh
    rw [← hst, ← hops]
    exact he _ _ (hmatch f h hfh)
  refine ⟨h, ?_⟩
  intro f g hfg
  rw [mul_assoc, mul_assoc, ← h f g hfg, inv_mul_cancel_left₀ hb]

end Langlands.Endoscopy.Tempered
