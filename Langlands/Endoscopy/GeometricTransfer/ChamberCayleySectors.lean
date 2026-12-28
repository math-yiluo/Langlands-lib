import Langlands.Endoscopy.GeometricTransfer.ChamberCayleyComparison

/-! # Sector jumps from sums of Cayley comparisons -/

noncomputable section
open Set Filter Topology
open scoped ContDiff
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer
open ArchOrbital.Chamber
universe u v w p q
variable {A : ArchOrbital.{u,v,w}} {D : Type} {charts : D → A.Chamber}
  {U : Type} [NormedAddCommGroup U] [NormedSpace ℝ U]
  {B : EllipticFamily charts} {x : A.Q} {v : U} {f g a : U → ℂ}

namespace Cayley

/-- All directional derivatives along the wall ray are words in derivatives
from the outside charts. -/
structure Jet (B : EllipticFamily charts) (x : A.Q) (v : U) (f : U → ℂ) : Prop where
  smooth : ContDiffAt ℝ ∞ f 0
  word : ∀ (n : ℕ) (u : Fin n → U), B.Word x (fun t => iteratedFDeriv ℝ n f (t • v) u)

namespace Jet
private theorem tendsto_ray (v : U) : Tendsto (fun t : ℝ => t • v) (𝓝[>] 0) (𝓝 0) := by
  have h : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  simpa using h.smul (tendsto_const_nhds (x := v))

private theorem finite_order (v : U) (hf : ContDiffAt ℝ ∞ f 0) (n : ℕ) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), ContDiffAt ℝ n f (t • v) :=
  (tendsto_ray v).eventually ((contDiffAt_infty.mp hf n).eventually (by simp))

theorem sub_iff (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0) :
    Jet B x v (f - g) ↔ ∀ (n : ℕ) (u : Fin n → U), B.Word x (fun t =>
      iteratedFDeriv ℝ n f (t • v) u - iteratedFDeriv ℝ n g (t • v) u) := by
  have he (n : ℕ) (u : Fin n → U) : (fun t : ℝ => iteratedFDeriv ℝ n (f - g) (t • v) u)
      =ᶠ[𝓝[>] 0] fun t => iteratedFDeriv ℝ n f (t • v) u - iteratedFDeriv ℝ n g (t • v) u := by
    filter_upwards [finite_order v hf n, finite_order v hg n] with t h1 h2
    rw [iteratedFDeriv_sub_apply h1 h2]
    rfl
  exact ⟨fun h n u => (h.word n u).congr (he n u), fun h =>
    ⟨hf.sub hg, fun n u => (h n u).congr (he n u).symm⟩⟩

theorem contact (hf : ContDiffAt ℝ ∞ f 0)
    (he : ∀ᶠ t in 𝓝[>] (0 : ℝ), t • v ∈ closure {z | f =ᶠ[𝓝 z] 0}) : Jet B x v f where
  smooth := hf
  word n u := by
    refine EllipticFamily.Word.zero.congr ?_
    filter_upwards [he, finite_order v hf n] with t ht hft
    let S := {z | f =ᶠ[𝓝 z] 0}
    have : (𝓝[S] (t • v)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp ht
    have hz : iteratedFDeriv ℝ n f (t • v) = 0 := by
      refine tendsto_nhds_unique_of_eventuallyEq
        ((hft.continuousAt_iteratedFDeriv (k := n) le_rfl).continuousWithinAt (s := S))
        tendsto_const_nhds ?_
      filter_upwards [self_mem_nhdsWithin] with z hz
      change f =ᶠ[𝓝 z] 0 at hz
      rw [(hz.iteratedFDeriv ℝ n).eq_of_nhds, iteratedFDeriv_zero]
      rfl
    rw [hz]
    rfl

private theorem add_word (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0)
    {n : ℕ} {u : Fin n → U}
    (h : B.Word x (fun t => iteratedFDeriv ℝ n f (t • v) u))
    (k : B.Word x (fun t => iteratedFDeriv ℝ n g (t • v) u)) :
    B.Word x (fun t => iteratedFDeriv ℝ n (f + g) (t • v) u) := by
  refine (h.add k).congr ?_
  filter_upwards [finite_order v hf n, finite_order v hg n] with t h1 h2
  rw [iteratedFDeriv_add_apply h1 h2]
  rfl

theorem add (h : Jet B x v f) (k : Jet B x v g) : Jet B x v (f + g) :=
  ⟨h.smooth.add k.smooth, fun n u => add_word h.smooth k.smooth (h.word n u) (k.word n u)⟩

private def dir (f : U → ℂ) (z : U) : U → ℂ := fun y => fderiv ℝ f y z

private theorem dir_smooth (hf : ContDiffAt ℝ ∞ f 0) (z : U) : ContDiffAt ℝ ∞ (dir f z) 0 :=
  (hf.fderiv_right (m := ∞) (by simp)).clm_apply contDiffAt_const

private theorem dir_eq (v : U) (hf : ContDiffAt ℝ ∞ f 0) {n : ℕ} (u : Fin (n + 1) → U) :
    (fun t : ℝ => iteratedFDeriv ℝ n (dir f (u (Fin.last n))) (t • v) (Fin.init u)) =ᶠ[𝓝[>] 0]
      fun t => iteratedFDeriv ℝ (n+1) f (t • v) u := by
  let e := ContinuousLinearMap.apply ℝ ℂ (u (Fin.last n))
  have hd : ContDiffAt ℝ ∞ (fderiv ℝ f) 0 := hf.fderiv_right (by simp)
  filter_upwards [(tendsto_ray v).eventually ((contDiffAt_infty.mp hd n).eventually (by simp))]
    with t ht
  change iteratedFDeriv ℝ n (e ∘ fderiv ℝ f) (t • v) (Fin.init u) = _
  rw [e.iteratedFDeriv_comp_left ht le_rfl, iteratedFDeriv_succ_apply_right]
  rfl

private theorem derivative (h : Jet B x v f) (z : U) : Jet B x v (dir f z) where
  smooth := dir_smooth h.smooth z
  word n u := by
    let w : Fin (n+1) → U := Fin.snoc u z
    refine (h.word _ w).congr ?_
    simpa only [w, Fin.init_snoc, Fin.snoc_last] using (dir_eq v h.smooth w).symm

private theorem dir_mul (ha : ContDiffAt ℝ ∞ a 0) (hf : ContDiffAt ℝ ∞ f 0) (z : U) :
    dir (a * f) z =ᶠ[𝓝 0] a * dir f z + dir a z * f := by
  filter_upwards [(contDiffAt_infty.mp ha 1).eventually (by simp),
    (contDiffAt_infty.mp hf 1).eventually (by simp)] with y h1 h2
  simp only [dir, Pi.add_apply, Pi.mul_apply, fderiv_mul (h1.differentiableAt (by simp))
    (h2.differentiableAt (by simp)), add_apply, smul_apply,
    smul_eq_mul, mul_comm (f y)]

/-- Multiplication by a smooth change of normalization preserves all the word estimates. -/
theorem mul (h : Jet B x v f) (ha : ContDiffAt ℝ ∞ a 0) : Jet B x v (a * f) where
  smooth := ha.mul h.smooth
  word n u := by
    induction n generalizing a f with
    | zero =>
      have hb : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ^ 0 * ‖a (t • v)‖ ≤ ‖a 0‖ + 1 := by
        have hl := (ha.continuousAt.tendsto.comp (tendsto_ray v)).norm
        filter_upwards [hl.eventually (gt_mem_nhds (lt_add_one ‖a 0‖))] with t ht
        rw [pow_zero, one_mul]
        exact le_of_lt ht
      refine ((h.word 0 u).mul (fun t => a (t • v)) 0 (‖a 0‖ + 1) (by positivity) hb).congr ?_
      exact Eventually.of_forall fun t => by simp [iteratedFDeriv_zero_apply]
    | succ n ih =>
      let z := u (Fin.last n)
      have h1 := ih (h.derivative z) ha (Fin.init u)
      have h2 := ih h (dir_smooth ha z) (Fin.init u)
      have h3 := add_word (ha.mul (dir_smooth h.smooth z)) ((dir_smooth ha z).mul h.smooth) h1 h2
      refine h3.congr (EventuallyEq.trans ?_ (dir_eq v (ha.mul h.smooth) u))
      filter_upwards [(tendsto_ray v).eventually ((dir_mul ha h.smooth z).iteratedFDeriv ℝ n)]
        with t ht
      exact congrArg (fun M => M (Fin.init u)) ht.symm

end Jet

open Langlands.RealReductive Langlands.RealReductive.RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

/-- Differences generated by ordinary group comparisons and functions that
vanish on open sets accumulating at the wall ray. Coefficients may be smooth
germs at the origin. -/
inductive Generated (B : EllipticFamily charts) (x : A.Q) (v : U) : (U → ℂ) → Prop
  | contact {f : U → ℂ} (hf : ContDiffAt ℝ ∞ f 0)
      (he : ∀ᶠ t in 𝓝[>] (0 : ℝ), t • v ∈ closure {z | f =ᶠ[𝓝 z] 0}) : Generated B x v f
  | wall {𝔸 : Type p} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
      [IsModuleTopology ℝ 𝔸] {G : Type q} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      {R : RealReductiveGroup 𝔸 G} {H H' : LieSubalgebra ℝ R.lieAlgebra}
      {P : Finset (H →ₗ[ℝ] ℂ)} {P' : Finset (H' →ₗ[ℝ] ℂ)} {L : Wall R H H' P P'}
      {f g : U → ℂ} (C : L.Comparison B x v f g) (hf : ContDiffAt ℝ ∞ f 0)
      (hg : ContDiffAt ℝ ∞ g 0) : Generated B x v (f - g)
  | add {f g : U → ℂ} (h : Generated B x v f) (k : Generated B x v g) : Generated B x v (f + g)
  | mul {a f : U → ℂ} (h : Generated B x v f) (ha : ContDiffAt ℝ ∞ a 0) : Generated B x v (a * f)

theorem Generated.jet (h : Generated B x v f) : Jet B x v f := by
  induction h with
  | contact hf he => exact Jet.contact hf he
  | wall C hf hg => exact (Jet.sub_iff hf hg).mpr (C.words hf hg)
  | add _ _ ih ik => exact ih.add ik
  | mul _ ha ih => exact ih.mul ha

end Cayley

namespace ArchOrbital.Chamber.EllipticFamily
variable (B) {i : B.I} (S : (B.piece i).Sectors)

/-- It suffices to compare the values of the chamber functions by Cayley
walls and agreement on open sets. -/
theorem jump_of_cayley [FiniteDimensional ℝ (B.piece i).base.E]
    (h : ∀ c d, S.walls.Meet c d →
      ∃ v ∈ S.walls.simple, v ∈ closure (S.walls.sector c) ∧ v ∈ closure (S.walls.sector d) ∧
        ∀ x : A.Q, Cayley.Generated B x v (S.extend c x - S.extend d x)) : B.Jump S := by
  apply B.jump_of_words S
  intro c d hcd
  obtain ⟨v, hv, hc, hd, he⟩ := h c d hcd
  exact ⟨v, hv, hc, hd, fun x => (Cayley.Jet.sub_iff (S.smooth c x) (S.smooth d x)).mp (he x).jet⟩

end ArchOrbital.Chamber.EllipticFamily
end Langlands.Endoscopy.GeometricTransfer
