import Langlands.Endoscopy.Tempered.ProjectedSourceStatement
import Langlands.Endoscopy.Tempered.TableOperatorDetectionProof
import Langlands.Endoscopy.Tempered.TwoCosetDetectionProof
import Langlands.Endoscopy.Tempered.TransportedActionProof
import Langlands.Endoscopy.Tempered.TableTraceProof
import Langlands.Endoscopy.Tempered.SimultaneousTraceProof
import Langlands.BaseChange.TwistedLocalGroupTransport
import Langlands.BaseChange.SigmaLiftTransport

/-! # Aggregating paired operators on projected tests -/

noncomputable section
open scoped Classical
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open Simultaneous HarmonicAnalysis MeasureTheory BaseChange TablePlace

universe u v w i g r o a j y t l q k b x c G V f h

private theorem pull_average {H : Type g} [Group H] [TopologicalSpace H]
    {c : H ≃ₜ* H} (hc : Function.Involutive c) (s : SchwartzBruhat H) :
    Hecke.TestFunction.pullback c.symm.toHomeomorph (outerAverage c s) = outerAverage c s := by
  ext x
  have h : c.symm (c.symm x) = x := by
    apply c.injective
    rw [c.apply_symm_apply]
    exact c.injective (by rw [c.apply_symm_apply, hc x])
  change (2 : ℂ)⁻¹ * (s (c.symm x) + s (c.symm (c.symm x))) =
    2⁻¹ * (s x + s (c.symm x))
  rw [h, add_comm]

private theorem group_orbits {I : Type j} [Fintype I] {Z : Type k} [Fintype Z]
    (pick : I → Z) (m : I → ℕ) (n : ℕ) (hn : ∀ d, (∑ i, if pick i = d then m i else 0) = n)
    (v : Z → ℂ) : (∑ i, (m i : ℂ) * v (pick i)) = (n : ℂ) * ∑ d, v d := by
  have h (d : Z) : (∑ i, if pick i = d then (m i : ℂ) else 0) = (n : ℂ) := by
    simpa only [Nat.cast_sum, apply_ite Nat.cast, Nat.cast_zero] using congrArg (fun t : ℕ => (t : ℂ)) (hn d)
  rw [Finset.mul_sum]
  conv_rhs =>
    arg 2
    ext d
    rw [← h d, Finset.sum_mul]
  rw [Finset.sum_comm (s := Finset.univ (α := Z))]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp [ite_mul]

private theorem orbit_trace {H : Type g} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H]
    [MeasurableSpace H] [BorelSpace H] (ν : Measure H) [ν.IsHaarMeasure]
    {c : H ≃ₜ* H} (hc : Function.Involutive c) (hp : MeasurePreserving c ν ν)
    {I : Type j} [Fintype I] {A : I → Type y} [∀ i, AddCommGroup (A i)] [∀ i, Module ℂ (A i)]
    {R : ∀ i, Representation ℂ H (A i)} (hR : ∀ i, IsAdmissible (R i))
    {B : ∀ i, (R i).IntertwiningMap (R i)} {m : I → ℕ}
    {Z : Type k} [Fintype Z] {W : Z → Type b} [∀ d, AddCommGroup (W d)] [∀ d, Module ℂ (W d)]
    {Y : ∀ d, Representation ℂ H (W d)} (hY : ∀ d, IsAdmissible (Y d))
    {T : ∀ d, (Y d).IntertwiningMap (Y d)} {n : ℕ}
    (hs : OrbitSelection c R B m Y T n) (s : SchwartzBruhat H) :
    operatorSum ν R hR (fun i => (m i : ℂ) • B i) (outerAverage c s) =
      (n : ℂ) * operatorSum ν Y hY T (outerAverage c s) := by
  obtain ⟨pick, he, hn⟩ := hs
  have tr (i : I) : twistedDistribution ν (R i) (hR i) (B i).toLinearMap (outerAverage c s) =
      twistedDistribution ν (Y (pick i)) (hY _) (T (pick i)).toLinearMap (outerAverage c s) := by
    rcases he i with ⟨e,h⟩ | ⟨e,h⟩
    · rw [← twistedDistribution_eq_of_equivalent ν (hR i) (hY _) e, h]
    · obtain ⟨ha, ht⟩ := twistedDistributionEquiv H H c ν _ (Y (pick i)) (hY _)
      rw [← twistedDistribution_eq_of_equivalent ν (hR i) ha e, h]
      simpa only [hp.map_eq, pull_average hc] using ht (T (pick i)).toLinearMap (outerAverage c s)
  simp only [operatorSum, LinearMap.sum_apply, Representation.IntertwiningMap.toLinearMap_smul,
    twistedDistribution_smul, LinearMap.smul_apply, smul_eq_mul, tr]
  exact group_orbits pick m n hn
    (fun d => twistedDistribution ν (Y d) (hY _) (T d).toLinearMap (outerAverage c s))

private theorem constant_count {H : Type g} [Group H] [TopologicalSpace H]
    [IsTopologicalGroup H] [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H]
    [MeasurableSpace H] [BorelSpace H] (ν : Measure H) [ν.IsHaarMeasure]
    {I : Type j} [Fintype I] {A : I → Type y} [∀ i, AddCommGroup (A i)] [∀ i, Module ℂ (A i)]
    (R : ∀ i, Representation ℂ H (A i)) (hR : ∀ i, IsAdmissible (R i))
    (B : ∀ i, (R i).IntertwiningMap (R i)) (z : ℂ) (s : SchwartzBruhat H) :
    operatorSum ν R hR (fun i => z • B i) s = z * operatorSum ν R hR B s := by
  simp only [operatorSum, LinearMap.sum_apply, Representation.IntertwiningMap.toLinearMap_smul,
    twistedDistribution_smul, LinearMap.smul_apply, smul_eq_mul, Finset.mul_sum]

set_option maxHeartbeats 650000 in
theorem projectedSource : ProjectedSourceStatement.{u,v,w,i,g,r,o,a,j,y,t,l,q,k,b,x,c,G,V,f,h} := by
  intro P _ _ hc Z _ W _ _ Y hY T n hn hs op α
  have hi : (P.sourceIndex : ℂ) ≠ 0 := by
    unfold sourceIndex
    cases P.B.C.kind (P.B.P P.x).group <;> norm_num [ECR.Kind.index]
  have hd : P.LocalDetection.{u,v,w,i,g,r,o,a,j,y,t,l,q} := by
    rcases hs with ⟨D,_⟩ | ⟨D,_⟩
    · exact Or.inl ⟨D⟩
    · exact Or.inr ⟨D⟩
  have hval (s : SchwartzBruhat P.H) :
      P.R.value P.p P.z (P.extend (outerAverage P.c s)) = α * op (outerAverage P.c s) := by
    rcases hs with ⟨D,h⟩ | ⟨D,h⟩
    · have he := (tableOperatorDetection.{u,v,w,i,g,r,o,a,j,y,t,0,0} P.R P.p P.z P.haar rfl
        D.ε P.c D.conj D.preserves D.Y D.adm D.T D.S).1 (outerAverage P.c s)
      rw [he.2, orbit_trace P.haar hc D.preserves D.adm hY h]
      exact (mul_assoc _ _ _).symm
    · have he := (twoCosetDetection P D).1 s
      have htr := orbit_trace P.haar hc D.preserves D.adm hY h s
      rw [constant_count] at htr
      rw [he.1, he.2, show α = (P.sourceIndex : ℂ)⁻¹ * (n : ℂ) from rfl,
        mul_assoc, ← htr, inv_mul_cancel_left₀ hi]
  refine ⟨hd, mul_ne_zero (inv_ne_zero hi) (Nat.cast_ne_zero.mpr hn), hval, ?_⟩
  intro X N F D d φ hφ s
  obtain ⟨e,hμ,hmodel,hφ⟩ := hφ
  obtain ⟨inc,proj,hr,hd',ha⟩ := ((transportedAction P).2 D d e hμ hmodel φ hφ).1
  let M := localModel D d
  let L : P.OperatorModel.{u,v,w,i,g,r,o,a,f,h,V} (D.pair d) φ :=
    ⟨M.V, inc, proj, hr, M.R, hd', fun f => M.action (φ f), ha,
      fun f => (M.hasFiniteTrace (φ f)).1⟩
  exact ((tableTrace.{u,v,w,i,g,r,o,a,f,h,V,r,r} P (D.pair d) φ L).1 s).trans (hval s)

end Langlands.Endoscopy.Tempered
