import Langlands.Endoscopy.GeometricTransfer.ChamberCayley
import Langlands.Analysis.LineDerivWordCalculus

/-! # Reading derivatives on the transformed Cartan from ordinary chart values -/

noncomputable section
open Set Filter Topology Langlands.Analysis
open scoped ContDiff
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.Cayley

section Calculus
variable {V U : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
  [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- A chart formula on germs accumulating at the origin. The origin need not
itself be an interior point of agreement. -/
def Patch (F : V → ℂ) (f : U → ℂ) (M : V →ₗ[ℝ] U) (y : U) (a : ℂ) : Prop :=
  (0 : V) ∈ closure {z | F =ᶠ[𝓝 z] fun v => a * f (y + M v)}

theorem line_at {f : V → ℂ} {n : ℕ} {z : V} (hf : ContDiffAt ℝ n f z) (u : Fin n → V) :
    lineDerivWord (List.ofFn u) f z = iteratedFDeriv ℝ n f z u := by
  induction n generalizing z with
  | zero => simp [iteratedFDeriv_zero_apply]
  | succ n ih =>
    rw [List.ofFn_succ, lineDerivWord_cons]
    have ht : ContDiffAt ℝ n f z := hf.of_le (Nat.cast_le.mpr (Nat.le_succ n))
    have he : (fun t : ℝ => lineDerivWord (List.ofFn fun i => u i.succ) f (z + t • u 0))
        =ᶠ[𝓝 0] fun t : ℝ => iteratedFDeriv ℝ n f (z + t • u 0) (fun i => u i.succ) := by
      filter_upwards [(tendsto_add_smul z (u 0)).eventually (ht.eventually (by simp))] with t h
      exact ih h _
    have hd := hf.differentiableAt_iteratedFDeriv (Nat.cast_lt.mpr (Nat.lt_succ_self n))
    have hl : HasDerivAt (fun t : ℝ => z + t • u 0) (u 0) 0 := by
      simpa only [one_smul] using ((hasDerivAt_id' (0 : ℝ)).smul_const (u 0)).const_add z
    have hc := hd.hasFDerivAt.comp_hasDerivAt_of_eq (0 : ℝ) hl (by simp)
    have ha := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => V) ℂ
      (fun i => u i.succ)).hasFDerivAt.comp_hasDerivAt (0 : ℝ) hc
    rw [he.deriv_eq, iteratedFDeriv_succ_apply_left]
    exact ha.deriv

theorem line_continuousAt {f : V → ℂ} {n : ℕ} {z : V} (hf : ContDiffAt ℝ n f z)
    (u : Fin n → V) : ContinuousAt (lineDerivWord (List.ofFn u) f) z := by
  have hc := (ContinuousMultilinearMap.apply ℝ (fun _ : Fin n => V) ℂ u).continuous
    |>.continuousAt.comp (hf.continuousAt_iteratedFDeriv (k := n) le_rfl)
  apply hc.congr_of_eventuallyEq
  filter_upwards [hf.eventually (by simp)] with y hy
  exact line_at hy u

theorem line_affine (M : V →ₗ[ℝ] U) (y : U) (a : ℂ) {f : U → ℂ}
    {n : ℕ} (hf : ContDiffAt ℝ n f y) (u : Fin n → V) :
    lineDerivWord (List.ofFn u) (fun v => a * f (y + M v)) 0 =
      a * iteratedFDeriv ℝ n f y (M ∘ u) := by
  change lineDerivWord (List.ofFn u) (fun v => (a • f) (y + M v)) 0 = _
  rw [lineDerivWord_comp_affine M y (a • f), map_zero, add_zero, List.map_ofFn,
    line_at (f := a • f) (hf.const_smul a), iteratedFDeriv_const_smul_apply hf]
  rfl

theorem Patch.derivative [FiniteDimensional ℝ V] {M : V →ₗ[ℝ] U} {y : U} {a : ℂ}
    {F : V → ℂ} {f : U → ℂ} (h : Patch F f M y a) {n : ℕ}
    (hF : ContDiffAt ℝ n F 0) (hf : ContDiffAt ℝ n f y) (u : Fin n → V) :
    lineDerivWord (List.ofFn u) F 0 = a * iteratedFDeriv ℝ n f y (M ∘ u) := by
  rw [← line_affine M y a hf u]
  have hg : ContDiffAt ℝ n (fun v => a * f (y + M v)) 0 := by
    apply ContDiffAt.const_smul (c := a)
    exact ContDiffAt.comp (f := fun v => y + M v) 0 (by simpa using hf)
      (contDiffAt_const.add M.toContinuousLinearMap.contDiff.contDiffAt)
  let S := {z | F =ᶠ[𝓝 z] fun v => a * f (y + M v)}
  have : (𝓝[S] (0 : V)).NeBot := mem_closure_iff_nhdsWithin_neBot.mp h
  refine tendsto_nhds_unique_of_eventuallyEq (line_continuousAt hF u |>.continuousWithinAt (s := S))
    (line_continuousAt hg u |>.continuousWithinAt (s := S)) ?_
  filter_upwards [self_mem_nhdsWithin] with z hz
  exact (lineDerivWord_eventuallyEq _ hz).eq_of_nhds

end Calculus

open Langlands.RealReductive Langlands.RealReductive.RealReductiveGroup
open ArchOrbital.Chamber
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
universe u v w p q
variable {A : ArchOrbital.{u,v,w}} {D : Type} {charts : D → A.Chamber}
  {B : EllipticFamily charts} {x : A.Q}
  {𝔸 : Type p} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type q} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {H H' : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (H →ₗ[ℝ] ℂ)} {P' : Finset (H' →ₗ[ℝ] ℂ)}

local notation "E'" => R.cartanZeroLieAlgebra H'
namespace Wall
variable {L : Wall R H H' P P'}

/-- Values in one outside chart determine all ordinary transformed words. -/
theorem transformed (F : L.Test) {d : D} (hd : B.Outside d) (M : E' →ₗ[ℝ] (charts d).E)
    (a : ℂ) (y : ℝ → (charts d).E) (hy : ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖y t‖ ≤ t)
    (h : ∀ᶠ t in 𝓝[>] (0 : ℝ), Patch
      (fun v => F.extend (L.z t * R.rhoCoverExp L.connected L.cartan' L.pos' v))
      ((charts d).extend x) M (y t) a) (l : List E') :
    B.Word x (fun t => R.rhoCoverIteratedDerivative H' P' l F.extend (L.z t)) := by
  have ht : Tendsto y (𝓝[>] 0) (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    exact squeeze_zero' (Eventually.of_forall fun t => norm_nonneg _) hy
      (tendsto_id.mono_left nhdsWithin_le_nhds)
  have hc := contDiffAt_infty.mp ((charts d).smooth x) l.length
  refine (EllipticFamily.Word.const_mul a (.derivative d hd l.length (M ∘ l.get) y hy)).congr ?_
  filter_upwards [L.simple, h, ht.eventually (hc.eventually (by simp))] with t hs hh hf
  have hs' := (isRhoCoverSmoothOn_iff L.connected L.cartan' L.pos').mp F.smooth _ hs.2.2.2
  have he := hh.derivative (contDiffAt_infty.mp hs' l.length) hf l.get
  rw [List.ofFn_get, ← rhoCoverIteratedDerivative_mul_rhoCoverExp L.connected L.cartan' L.pos',
    rhoCoverExp_zero, mul_one] at he
  exact he.symm

end Wall
end Langlands.Endoscopy.GeometricTransfer.Cayley
