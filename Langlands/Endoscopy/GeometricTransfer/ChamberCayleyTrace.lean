import Langlands.Endoscopy.GeometricTransfer.ChamberCayleyChart

/-! # Recovering normal traces from the two neighboring sectors -/

noncomputable section
open Set Filter Topology Langlands.Analysis
open scoped ContDiff
set_option autoImplicit false
namespace Langlands.Endoscopy.GeometricTransfer.Cayley.Wall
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
  {L : Wall R H H' P P'} {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

local notation "E" => R.cartanZeroLieAlgebra H

/-- A value formula in a neighborhood of each approaching normal point.
The size of this neighborhood can depend on both parameters. -/
def Side (F : L.Test) (l : Filter ℝ) (M : E →ₗ[ℝ] U) (v : U) (a : ℂ) (f : U → ℂ) : Prop :=
  ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ᶠ r in l,
    (fun z => R.invariantIntegral H P L.ν F.f (L.s t * R.rhoCoverExp L.connected L.cartan L.pos z))
      =ᶠ[𝓝 (r • L.T)] fun z => a * f (t • v + M z)

/-- Common choice of coordinates and normalization on the two sides. -/
structure Faces (F : L.Test) (M : E →ₗ[ℝ] U) (v : U) (a : ℂ) (f g : U → ℂ) : Prop where
  right : Side F (𝓝[>] 0) M v a f
  left : Side F (𝓝[<] 0) M v a g

set_option maxHeartbeats 1600000
variable {F : L.Test} {M : R.cartanZeroLieAlgebra H →ₗ[ℝ] U} {v : U} {a : ℂ} {f g : U → ℂ}

theorem Side.limit {l : Filter ℝ} (h : Side F l M v a f) (hl : l ≤ 𝓝 0)
    (hf : ContDiffAt ℝ ∞ f 0) {n : ℕ} (u : Fin n → E) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), Tendsto (fun r : ℝ => R.rhoCoverExtend H P
      (R.rhoCoverIteratedDerivative H P (List.ofFn u) (R.invariantIntegral H P L.ν F.f))
      (R.rhoCoverCurve H P (L.s t : R.cartanSubgroup H × ℂˣ) (r • L.T))) l
      (𝓝 (a * iteratedFDeriv ℝ n f (t • v) (M ∘ u))) := by
  have ht : Tendsto (fun t : ℝ => t • v) (𝓝[>] 0) (𝓝 0) := by
    have h₀ : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using h₀.smul (tendsto_const_nhds (x := v))
  filter_upwards [h, ht.eventually ((contDiffAt_infty.mp hf n).eventually (by simp))] with t he hc
  let φ := fun z => a * f (t • v + M z)
  have hφ : ContDiffAt ℝ n φ 0 := by
    apply ContDiffAt.const_smul (c := a)
    exact ContDiffAt.comp (f := fun z => t • v + M z) 0 (by simpa using hc)
      (contDiffAt_const.add M.toContinuousLinearMap.contDiff.contDiffAt)
  have hr : Tendsto (fun r : ℝ => r • L.T) l (𝓝 0) := by
    simpa using (tendsto_id.mono_left hl).smul (tendsto_const_nhds (x := L.T))
  rw [← line_affine M _ a hc u]
  refine ((line_continuousAt hφ u).tendsto.comp hr).congr' ?_
  filter_upwards [he] with r hr'
  rw [rhoCoverExtend_rhoCoverCurve L.connected L.cartan L.pos,
    rhoCoverIteratedDerivative_mul_rhoCoverExp L.connected L.cartan L.pos]
  exact (lineDerivWord_eventuallyEq _ hr').eq_of_nhds.symm

theorem Faces.trace (h : Faces F M v a f g) (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0)
    {n : ℕ} (u : Fin n → E) : L.Trace F (List.ofFn u) (fun t => a *
      (iteratedFDeriv ℝ n f (t • v) (M ∘ u) - iteratedFDeriv ℝ n g (t • v) (M ∘ u))) := by
  filter_upwards [h.right.limit nhdsWithin_le_nhds hf u, h.left.limit nhdsWithin_le_nhds hg u]
    with t hr hl
  exact ⟨_, _, mul_sub _ _ _, hr, hl⟩

/-- Order zero gives a bounded reference jump. -/
theorem Faces.bounded (h : Faces F M v a f g) (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0) :
    ∃ (b : ℝ → ℂ) (C : ℝ), L.Trace F [] b ∧ 0 ≤ C ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖b t‖ ≤ C := by
  let b := fun t : ℝ => a * (f (t • v) - g (t • v))
  have hb : L.Trace F [] b := by
    simpa [b, iteratedFDeriv_zero_apply] using h.trace hf hg (Fin.elim0 : Fin 0 → E)
  have ht : ContinuousAt (fun t : ℝ => t • v) 0 := continuousAt_id.smul continuousAt_const
  have hc : ContinuousAt b 0 := by
    apply ContinuousAt.mul continuousAt_const
    exact ContinuousAt.comp (f := fun t : ℝ => t • v)
      (g := f - g) (by simpa using hf.continuousAt.sub hg.continuousAt) ht
  refine ⟨b, ‖b 0‖ + 1, hb, by positivity, ?_⟩
  filter_upwards [(hc.norm.tendsto.mono_left nhdsWithin_le_nhds).eventually
    (gt_mem_nhds (lt_add_one _))] with t ht'
  exact ht'.le

/-- The comparison in arbitrary directions follows by lifting each direction
through the common coordinate map. -/
theorem Faces.words (h : Faces F M v a f g) (hf : ContDiffAt ℝ ∞ f 0) (hg : ContDiffAt ℝ ∞ g 0)
    (hM : Function.Surjective M) (ha : a ≠ 0)
    (hw : ∀ (w : List E) (j : ℝ → ℂ), L.Trace F w j → B.Word x j)
    (n : ℕ) (u : Fin n → U) : B.Word x (fun t =>
      iteratedFDeriv ℝ n f (t • v) u - iteratedFDeriv ℝ n g (t • v) u) := by
  choose y hy using fun i => hM (u i)
  have ht := h.trace hf hg y
  rw [show M ∘ y = u from funext hy] at ht
  refine ((hw _ _ ht).const_mul a⁻¹).congr (Eventually.of_forall fun t => ?_)
  exact inv_mul_cancel_left₀ ha _

end Langlands.Endoscopy.GeometricTransfer.Cayley.Wall
