import Langlands.Stabilization.Local.WeightedCharacters.InnerStability
import Langlands.Stabilization.Local.WeightedCharacters.CompactSpectralProof

/-! # Proof of stability in the inner case -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Local.WeightedCharacters

open Endoscopy.SimultaneousTransfer MeasureTheory Filter Classical Finset
open scoped Topology

universe u v w r k t j

variable {W : Type k} [Group W] [TopologicalSpace W]
    {Λ : Type w} [PartialOrder Λ] [Fintype Λ] {A B SA SB : Λ → Tests.{u,v}}
    {D : CharacterMaps A B} {S : StableSystem.{u,v,w,r,k} A SA W} {g : Λ}

section Subtraction

variable (S) {V : Type*} [AddCommGroup V] [Module ℂ V]

omit [PartialOrder Λ] [Fintype Λ] in
lemma subtract_step (b : CompactSystem.Row A V) (h : Λ) (x : (A h).Q) :
    S.subtract b h x = b h x - ∑ s : S.Proper h, S.coeff h s •
      S.subtract b (S.child h s) (S.lift (S.child h s) (S.transfer h s x)) := by
  unfold StableSystem.subtract
  rw [WellFounded.fix_eq]
  simp only [StableSystem.step, LinearMap.sub_apply, LinearMap.sum_apply,
    LinearMap.smul_apply, LinearMap.comp_apply]

omit [PartialOrder Λ] [Fintype Λ] in
lemma subtract_linear (b : CompactSystem.Row A V) (τ : V →ₗ[ℂ] ℂ)
    (h : Λ) (x : (A h).Q) :
    S.subtract (fun a => τ.comp (b a)) h x = τ (S.subtract b h x) := by
  induction h using (measure S.dim).wf.induction with
  | h h ih =>
    rw [subtract_step, subtract_step S b, map_sub, map_sum, LinearMap.comp_apply]
    congr 1
    refine sum_congr rfl fun s _ => ?_
    rw [map_smul, ih (S.child h s) (S.smaller h s)]

omit [PartialOrder Λ] [Fintype Λ] in
lemma subtract_meromorphic (b : ℂ → CompactSystem.Row A ℂ)
    (hb : ∀ h x, Meromorphic (fun z => b z h x)) (h : Λ) (x : (A h).Q) :
    Meromorphic (fun z => S.subtract (b z) h x) := by
  induction h using (measure S.dim).wf.induction with
  | h h ih =>
    simp only [subtract_step S _ h x, smul_eq_mul]
    intro z
    apply (hb h x z).sub
    refine MeromorphicAt.fun_sum fun s _ => ?_
    exact (MeromorphicAt.const (S.coeff h s) z).mul (ih (S.child h s) (S.smaller h s) _ z)

variable {U : Type t} [MeasurableSpace U]

private lemma weighted_contour {ι : Type r} [Fintype ι] (μ : Measure U) (e F : U → ℂ)
    (c : ι → ℂ) (G : ι → U → ℂ) (a : ℂ) (b : ι → ℂ)
    (hF : Integrable (fun y => Complex.exp (-e y) * F y) μ ∧ contourCoefficient μ e F = a)
    (hG : ∀ i, Integrable (fun y => Complex.exp (-e y) * G i y) μ ∧
      contourCoefficient μ e (G i) = b i) :
    Integrable (fun y => Complex.exp (-e y) * (F y - ∑ i, c i * G i y)) μ ∧
      contourCoefficient μ e (fun y => F y - ∑ i, c i * G i y) = a - ∑ i, c i * b i := by
  have hi : ∀ i ∈ (univ : Finset ι), Integrable (fun y => c i * (Complex.exp (-e y) * G i y)) μ :=
    fun i _ => (hG i).1.const_mul _
  unfold contourCoefficient
  simp only [mul_sub, Finset.mul_sum, mul_left_comm (Complex.exp _) (c _)]
  refine ⟨hF.1.sub (integrable_finsetSum _ hi), ?_⟩
  rw [integral_sub hF.1 (integrable_finsetSum _ hi), integral_finsetSum _ hi]
  refine congrArg₂ (· - ·) hF.2 (sum_congr rfl fun i _ => ?_)
  rw [integral_const_mul]
  exact congrArg (c i * ·) (hG i).2

omit [PartialOrder Λ] [Fintype Λ] in
lemma subtract_contour (μ : Measure U) (e : U → ℂ) (b : U → CompactSystem.Row A ℂ)
    (a : CompactSystem.Row A ℂ)
    (hb : ∀ h x, Integrable (fun y => Complex.exp (-e y) * b y h x) μ ∧
      contourCoefficient μ e (fun y => b y h x) = a h x) (h : Λ) (x : (A h).Q) :
    Integrable (fun y => Complex.exp (-e y) * S.subtract (b y) h x) μ ∧
      contourCoefficient μ e (fun y => S.subtract (b y) h x) = S.subtract a h x := by
  induction h using (measure S.dim).wf.induction with
  | h h ih =>
    let test := fun s => S.lift (S.child h s) (S.transfer h s x)
    simp only [subtract_step S _ h x, smul_eq_mul]
    exact weighted_contour μ e (fun y => b y h x) (S.coeff h)
      (fun s y => S.subtract (b y) (S.child h s) (test s)) (a h x)
      (fun s => S.subtract a (S.child h s) (test s)) (hb h x)
      (fun s => ih (S.child h s) (S.smaller h s) (test s))

end Subtraction

namespace TemperedLine

variable (L : TemperedLine D S g)

lemma trace_identity (y : ℝ) (h : Λ) (x : (A h).Q) :
    S.subtract (D.compactInvariant (L.K y)) h x =
      L.trace y (S.stableTheta L.pst (L.θ L.m) h x) := by
  have he : D.compactInvariant (L.K y) = fun a =>
      (L.trace y).comp (L.pst.comp (L.θ L.m a)) := by
    rw [show L.K y = _ from funext (L.tempered y)]
    funext a
    exact ((compactComparison D L.θ L.recursion).2.2.2.2 L.m ((L.trace y).comp L.pst)).2.2.2.2 a
  rw [he]
  exact subtract_linear S (fun a => L.pst.comp (L.θ L.m a)) (L.trace y) h x

lemma meromorphic (h : Λ) (x : (A h).Q) :
    Meromorphic (fun z => S.subtract (D.compactInvariant (L.K z)) h x) :=
  subtract_meromorphic S _ (D.compactInvariant_meromorphic L.K L.mero) h x

lemma descends : S.Descends (D.compactInvariant (L.K L.z)) g := by
  intro x hx
  have hz : S.stableTheta L.pst (L.θ L.m) g x = 0 := LinearMap.mem_ker.mp (L.stableTheta hx)
  have he : ∀ y : ℝ, S.subtract (D.compactInvariant (L.K y)) g x = 0 := by
    intro y
    rw [L.trace_identity, hz, map_zero]
  exact LinearMap.mem_ker.mpr ((meromorphic_eq_of_real (L.meromorphic g x) (Meromorphic.const 0)
    he L.z).2 (L.regular x) continuousAt_const)

end TemperedLine

lemma TemperedCoefficient.descends (F : TemperedCoefficient.{u,v,w,r,k,t} D S g) :
    S.Descends (D.compactInvariant F.K) g := by
  intro x hx
  let K := fun a => (F.lines a).K (F.lines a).z
  have h := subtract_contour S F.μ F.e (fun a => D.compactInvariant (K a))
    (D.compactInvariant F.K) (D.compactInvariant_contour F.μ F.e K F.K F.coeff) g x
  have hz : ∀ a, S.subtract (D.compactInvariant (K a)) g x = 0 := fun a =>
    LinearMap.mem_ker.mp ((F.lines a).descends hx)
  rw [LinearMap.mem_ker, ← h.2]
  simp only [contourCoefficient, hz, mul_zero, integral_zero]

lemma CompactPiece.vanish (p : CompactPiece.{u,v,w,r,k,t} D S g) {f : (A g).Q}
    (h : S.proj g f = 0) : p.value f = 0 := by
  have ht := p.term.descends (LinearMap.mem_ker.mpr (p.stable f h))
  rw [value, LinearMap.mem_ker.mp ht, mul_zero]

theorem innerStability : InnerStabilityStatement.{u,v,w,r,k,t,j} := by
  intro W _ _ Λ _ _ A B SA SB D S g
  refine ⟨fun L => ⟨L.trace_identity, L.meromorphic, L.descends⟩,
    fun F => F.descends, ?_⟩
  intro H J incl θ cSI SI hinc hdiag hind htheta hcompare ι s p hdescent
  have hc : LinearMap.ker (S.proj g) ≤ LinearMap.ker (cSI g) := by
    intro f hf
    rw [LinearMap.mem_ker, hdescent]
    exact sum_eq_zero fun i _ => (p i).vanish (LinearMap.mem_ker.mp hf)
  have ho : LinearMap.ker (S.proj g) ≤ LinearMap.ker ((SI g).comp incl) := by
    intro f hf
    have e := LinearMap.mem_ker.mp (hc hf)
    rw [hcompare, sum_eq_single_of_mem (s := univ.filter (· ≤ g)) g (mem_filter.mpr ⟨mem_univ _, le_rfl⟩), hdiag] at e
    · exact LinearMap.mem_ker.mpr e
    · intro l hl hn
      have lt := lt_of_le_of_ne (mem_filter.mp hl).2 hn
      exact LinearMap.mem_ker.mp (hind l lt (LinearMap.mem_ker.mpr
        (htheta l lt f (LinearMap.mem_ker.mp hf))))
  refine ⟨hc, ho, fun a ha => ?_⟩
  rw [← hinc]
  exact LinearMap.mem_ker.mp (ho (LinearMap.mem_ker.mpr ha))

end Langlands.Stabilization.Local.WeightedCharacters
