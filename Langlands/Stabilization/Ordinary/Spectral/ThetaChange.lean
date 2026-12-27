import Langlands.Stabilization.Local.StableTransportProof
import Langlands.Stabilization.Local.EndoscopicTheta
import Langlands.Stabilization.Local.WeightedCharacters.InnerStabilityProof

/-! # Two orbital evaluations of recursive theta operators -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000

open Langlands.Stabilization.Local Langlands.Endoscopy.SimultaneousTransfer
open CompactSystem

namespace Langlands.Stabilization.Ordinary.Spectral

universe u v w r k l

variable {ι : Type w} {A B : ι → Tests.{u,v}}
  {W : Type k} [Group W] [TopologicalSpace W] (S : StableSystem.{u,v,w,r,k} A B W)
  {V : Type*} [AddCommGroup V] [Module ℂ V]
  (a b : V →ₗ[ℂ] ℂ) (base : Row A V)

variable {t : ∀ i, Module.End ℂ (A i).Q} (ht : S.Intertwines S t)
  (hd : ∀ i s, S.Descends base (S.child i s))
  (hb : ∀ i x, a (base i (t i x)) = b (base i x))

include ht hd hb in
theorem subtract_change (i : ι) (x : (A i).Q) :
    a (S.subtract base i (t i x)) = b (S.subtract base i x) := by
  have hh : ∀ i s, S.Descends (fun j => a.comp (base j)) (S.child i s) := by
    intro j s y hy
    rw [LinearMap.mem_ker, WeightedCharacters.subtract_linear S base a,
      LinearMap.mem_ker.mp (hd j s hy), map_zero]
  rw [← WeightedCharacters.subtract_linear S base a]
  exact (StableSystem.transport S S base _ b t ht hh (fun j y => (hb j y).symm) i x).symm

include ht hd hb in
theorem stable_change (i : ι) (hi : S.Descends base i) {x y : (B i).Q}
    (hy : S.proj i (t i (S.lift i x)) = y) :
    a (S.stable base i y) = b (S.stable base i x) := by
  rw [← hy, (S.descends_iff base i).mp hi, subtract_change S a b base ht hd hb]
  rfl

include ht hd hb in
theorem endoscopic_change {T : Tests.{u,v}} (P : EndoscopicFamily.{u,v,w,k,l} T B W)
    (hp : ∀ s, S.Descends base (P.groupAt s)) {x y : T.Q}
    (hy : ∀ s, S.proj (P.groupAt s) (t _ (S.lift _ (P.transfer s x))) = P.transfer s y) :
    a (P.theta S base y) = b (P.theta S base x) := by
  simp only [EndoscopicFamily.theta, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, map_sum, map_smul]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [stable_change S a b base ht hd hb _ (hp s) (hy s)]

variable [PartialOrder ι] [Fintype ι] (K : CompactSystem A)

/-- A change of the input tests and induced maps on orbital classes, compatible
with compact constant terms and with transfer to every proper child. -/
structure ThetaChange (K : CompactSystem A) (S : StableSystem.{u,v,w,r,k} A B W) where
  test : ∀ i, Module.End ℂ (A i).Test
  quot : ∀ i, Module.End ℂ (A i).Q
  compact : ∀ i j f, quot j (K.cφ j i f) = K.cφ j i (test i f)
  transfer : S.Intertwines S quot

namespace ThetaChange

variable {K S} (R : ThetaChange K S)
  {U : Type*} [AddCommGroup U] [Module ℂ U]
  (φ : ∀ i, (A i).Test →ₗ[ℂ] U) (θ : Row A U)
  (hθ : K.Recursion φ θ) (p : U →ₗ[ℂ] V)
  (hφ : ∀ i f, a (p (φ i (R.test i f))) = b (p (φ i f)))

omit [Fintype ι] in
theorem quot_classOf (i : ι) (f : (A i).Test) :
    R.quot i ((A i).classOf f) = (A i).classOf (R.test i f) := by
  simpa only [K.diag] using R.compact i i f

include hθ hφ in
theorem compact_change (i : ι) (x : (A i).Q) :
    a (p (θ i (R.quot i x))) = b (p (θ i x)) := by
  classical
  induction i using WellFoundedLT.induction with
  | ind i ih =>
    obtain ⟨f, rfl⟩ := (A i).kernel.mkQ_surjective x
    change a (p (θ i (R.quot i ((A i).classOf f)))) = b (p (θ i ((A i).classOf f)))
    rw [R.quot_classOf, hθ, hθ]
    simp only [map_sub, map_sum, hφ]
    congr 1
    refine Finset.sum_congr rfl fun j hj => ?_
    rw [← R.compact, ih j (Finset.mem_filter.mp hj).2]

include hθ hφ in
theorem stableTheta_change (hl : ∀ i s, S.Descends (fun j => p.comp (θ j)) (S.child i s))
    (i : ι) (f : (A i).Test) :
    a (S.stableTheta p θ i ((A i).classOf (R.test i f))) =
      b (S.stableTheta p θ i ((A i).classOf f)) := by
  rw [← R.quot_classOf]
  exact subtract_change S a b _ R.transfer hl (R.compact_change a b φ θ hθ p hφ) _ _

include hθ hφ in
theorem endoscopicTheta_change (hl : ∀ i s, S.Descends (fun j => p.comp (θ j)) (S.child i s))
    {T : Tests.{u,v}} (P : EndoscopicFamily.{u,v,w,k,l} T B W)
    (hp : ∀ s, S.Descends (fun j => p.comp (θ j)) (P.groupAt s)) {x y : T.Q}
    (hy : ∀ s, S.proj (P.groupAt s) (R.quot _ (S.lift _ (P.transfer s x))) = P.transfer s y) :
    a (P.theta S (fun j => p.comp (θ j)) y) =
      b (P.theta S (fun j => p.comp (θ j)) x) :=
  endoscopic_change S a b _ R.transfer hl (R.compact_change a b φ θ hθ p hφ) P hp hy

end ThetaChange

end Langlands.Stabilization.Ordinary.Spectral
