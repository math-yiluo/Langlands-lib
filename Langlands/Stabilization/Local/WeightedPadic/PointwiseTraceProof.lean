import Langlands.Stabilization.Local.WeightedPadic.PointwiseTrace
import Langlands.Stabilization.Local.WeightedPadic.TwistedInductionProof
import Langlands.Stabilization.Local.InductionKernelProof
import Langlands.Stabilization.Local.InductionEntriesProof
import Langlands.Stabilization.Local.InductionTraceProof
import Langlands.Stabilization.Local.TwistedIwasawaProof

/-! # Transfer of a pointwise operator through the compact kernel -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral HarmonicAnalysis
open InductionKernel InductionEntries TwistedIwasawa
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u

namespace PointwiseTrace

private theorem transfer {H V I : Type} [AddCommGroup H] [Module ℂ H] [FiniteDimensional ℂ H]
    [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V] [Fintype I]
    (p : I → V →ₗ[ℂ] H) (q : I → H →ₗ[ℂ] V) (c : I → ℂ)
    (T : Module.End ℂ H) (T' : Module.End ℂ V) (h : ∀ a x, q a (T x) = T' (q a x)) :
    LinearMap.trace ℂ H (T.comp (∑ a, c a • (p a).comp (q a))) =
      LinearMap.trace ℂ V (T'.comp (∑ a, c a • (q a).comp (p a))) := by
  have push {W : Type} [AddCommGroup W] [Module ℂ W] (A : Module.End ℂ W)
      (B : I → Module.End ℂ W) : A.comp (∑ a, c a • B a) = ∑ a, c a • A.comp (B a) := by
    ext x
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply, map_sum, map_smul]
  rw [push, push, map_sum, map_sum]
  apply Finset.sum_congr rfl
  intro a _
  rw [map_smul, map_smul, ← LinearMap.comp_assoc, LinearMap.trace_comp_comm']
  congr 2
  exact LinearMap.ext fun x => h a (p a x)

private theorem entry_zero {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {M : SourceSpace F}
    {E : Type} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    (e : Weighted.HeightImage M.α ≃+ Λ) (π : TemperedOmega.{u} M)
    (b : SchwartzBruhat (rationalPoints M.G)) : entry e π 0 b =
      (Hecke.integratedAction M.D.dg π.π.representation π.admissible.1 b).comp π.A.toLinearMap := by
  let D := heightCoordinates (Weighted.twistedHeight M.α) e 0
  have hz (x : Λ) : phase x 0 = 1 := by
    change phase x (QuotientAddGroup.mk (0 : E →ₗ[ℝ] ℝ)) = 1
    rw [phase_mk, LinearMap.zero_apply, Complex.ofReal_zero, zero_mul, Complex.exp_zero]
  have he : heightMultiply D.linear D.loc D.origin (fun y => phase y 0) b = b := by
    apply Subtype.ext
    funext m
    change phase (D.origin + D.linear (Additive.ofMul m)) 0 * b m = b m
    rw [hz, one_mul]
  unfold entry
  dsimp only
  rw [he]

end PointwiseTrace

open PointwiseTrace
open private Langlands.Stabilization.Local.InductionTrace.weights from
  Langlands.Stabilization.Local.InductionTraceProof

set_option maxHeartbeats 3500000 in
/-- The compact kernel trace is compatible with operators on section values. -/
theorem pointwiseTrace : PointwiseTraceStatement.{u} := by
  intro F _ _ _ _ _ X M L f
  obtain ⟨B, hB, -⟩ := (inductionEntries L f).2.1
  obtain ⟨⟨J, -, hx, hy⟩, -, hd⟩ := (inductionEntries L f).2.2 B hB
  refine ⟨J, ?_⟩
  intro N hN E _ _ Λ e π R P hΛ hX hR hP g hg H V _ _ _ _ _ _ i U j W hi hU hj hW T T' q he ht
  obtain ⟨col, hc, ha⟩ := inductionKernel inductionEntries twistedIwasawa L e π R P hP 0 f B hB
  have hz (x : sections L e π 0) : R 0 x = x := by
    have hu := (twistedInduction.{u,0,0} L e π hX hΛ).1
    have eq := hu.unique (y₁ := fun t => (R 0).trans (R t))
      (fun t v k h => (hR t (R 0 v) k h).trans (hR 0 v k h)) hR
    exact (R 0).injective (congrArg (fun A => A 0 x) eq)
  simp only [hz] at hc ha
  let K := OpenSubgroup.comap L.L.chart.K.subtype continuous_subtype_val N
  have : CompactSpace L.L.chart.K := isCompact_iff_compactSpace.mp L.L.chart.compact
  obtain ⟨I, hI, r, c, hs⟩ := Langlands.Stabilization.Local.InductionTrace.weights L.L.chart.dk (fun k => (X.D.ω k.val : ℂ))
    (X.D.continuous.comp continuous_subtype_val) K
  let p (k : L.L.chart.K) := i.leftInverse.comp ((col k).comp j)
  have hp (k : L.L.chart.K) (v : V) : i (p k v) = col k (j v) := by
    have hm : col k (j v) ∈ LinearMap.range i := by
      rw [hi.2]
      intro x n
      rw [hc, hc, hx x k n.val (hN n.property)]
    change i (i.leftInverse (col k (j v))) = _
    obtain ⟨y, hy⟩ := hm
    rw [← hy, LinearMap.leftInverse_apply_of_inj (LinearMap.ker_eq_bot.mpr hi.1)]
  have hop : U.comp i = ∑ a, c a • (p (r a)).comp (q (r a)) := by
    apply LinearMap.ext
    intro w
    apply hi.1
    apply Subtype.ext
    funext x
    apply Module.eval_apply_injective ℂ
    apply LinearMap.ext
    intro ℓ
    let ev : sections L e π 0 →ₗ[ℂ] π.π :=
      { toFun := fun b => b.val x
        map_add' := fun _ _ => rfl
        map_smul' := fun _ _ => rfl }
    let ψ : H →ₗ[ℂ] ℂ := ℓ.comp (ev.comp i)
    change ℓ (((i.comp U) (i w)).val x) = ψ ((∑ a, c a • (p (r a)).comp (q (r a))) w)
    rw [← hU, ha]
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, smul_eq_mul]
    have ha' (k : L.L.chart.K) : ℓ ((col k ((i w).val k.val)).val x) = ψ (p k (q k w)) := by
      change _ = ℓ ((i (p k (q k w))).val x)
      rw [hp, he]
    rw [hs (fun k => ℓ ((col k ((i w).val k.val)).val x))]
    · exact Finset.sum_congr rfl fun a _ => congrArg (c a * ·) (ha' (r a))
    · intro k t h
      have hw := (hi.2 (i w)).mp ⟨w, rfl⟩ k.val ⟨t.val, h⟩
      change ℓ ((col (k * t) ((i w).val (k.val * t.val))).val x) = _
      rw [hw, hc, hc, hy x k t (hN h)]
  have hdiag : g = ∑ a, c a • B (r a).val (r a) := by
    apply Subtype.ext
    funext m
    rw [hg, hd, Submodule.coe_sum, Finset.sum_apply]
    apply hs (fun k => B k.val k m)
    intro k t h
    change B (k.val * t.val) (k * t) m = _
    rw [hx k.val (k * t) t.val (hN h), hy k.val k t (hN h)]
  have hlevi : W.comp j = ∑ a, c a • (q (r a)).comp (p (r a)) := by
    apply LinearMap.ext
    intro v
    apply hj
    change (j.comp W) (j v) = _
    rw [← hW, hdiag]
    simp only [LinearMap.comp_apply, map_sum, map_smul, LinearMap.sum_apply, LinearMap.smul_apply]
    apply Finset.sum_congr rfl
    intro a _
    apply congrArg (c a • ·)
    rw [← he, hp, hc, entry_zero]
    rfl
  rw [hop, hlevi]
  exact transfer (fun a => p (r a)) (fun a => q (r a)) c T T' fun a => ht (r a)

end Langlands.Stabilization.Local.WeightedPadic
