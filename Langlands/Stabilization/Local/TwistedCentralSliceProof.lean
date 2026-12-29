import Langlands.Stabilization.Local.TwistedCentralSlice
import Langlands.Stabilization.Local.TwistedCentralProof
import Langlands.HarmonicAnalysis.Distribution.RenardConvolutionAlgebraProof

/-! # Comparing central averaging with an upper height cutoff -/

noncomputable section
open Classical MeasureTheory
namespace Langlands.Stabilization.Local.Twisted
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer HarmonicAnalysis
open Langlands.Stabilization.Local.Weighted Langlands.AlgebraicGeometry.PointTopology
open scoped Endoscopy.SimultaneousTransfer.PointInstances CategoryTheory.MonObj
attribute [local instance] twistedPointTotallyDisconnected

universe w

namespace CentralTower

private theorem coset_compact {Z Λ : Type} [Group Z] [TopologicalSpace Z]
    [IsTopologicalGroup Z] [AddCommGroup Λ] (k : Z → Λ)
    (add : ∀ z t, k (z * t) = k z + k t) (h : IsCompact {z | k z = 0}) (a : Λ) :
    IsCompact {z | k z = a} := by
  rcases Set.eq_empty_or_nonempty {z | k z = a} with he | ⟨t, ht⟩
  · rw [he]; exact isCompact_empty
  change k t = a at ht
  have eq : {z | k z = a} = (fun z => z * t) '' {z | k z = 0} := by
    ext z
    constructor
    · intro hz
      refine ⟨z * t⁻¹, ?_, inv_mul_cancel_right z t⟩
      change k (z * t⁻¹) = 0
      apply add_right_cancel (b := k t)
      rw [← add, inv_mul_cancel_right, zero_add, ht]
      exact hz
    · rintro ⟨x, hx, rfl⟩
      change k x = 0 at hx
      change k (x * t) = a
      rw [add, hx, zero_add, ht]
  rw [eq]
  exact h.image (continuous_id.mul continuous_const)

private theorem product_test {G Z Λ : Type} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [Group Z] [TopologicalSpace Z]
    [IsTopologicalGroup Z] [T2Space Z] [AddCommGroup Λ] (C : HeightChart G Λ)
    (i : Z →* G) (hi : Continuous i)
    (hk : IsCompact {z | C.linear (Additive.ofMul (i z)) = 0})
    (f : SchwartzBruhat G) (b : Λ → ℂ) (hb : (Function.support b).Finite) :
    ∃ K : SchwartzBruhat (G × Z), ∀ x z, K (x, z) = b (C.height x) * f (i z * x) := by
  let k (z : Z) := C.linear (Additive.ofMul (i z))
  have hmul (x y : G) : C.linear (Additive.ofMul (x * y)) =
      C.linear (Additive.ofMul x) + C.linear (Additive.ofMul y) :=
    map_add C.linear (Additive.ofMul x) (Additive.ofMul y)
  have hcos := coset_compact k (by
    intro z t
    unfold k
    rw [map_mul, hmul]) hk
  have hH : IsLocallyConstant C.height := C.loc.comp (fun a => C.origin + a)
  have hfin : (C.height '' tsupport f.val).Finite := by
    let _ : TopologicalSpace Λ := ⊥
    have : DiscreteTopology Λ := ⟨rfl⟩
    exact (f.hasCompactSupport.isCompact.image hH.continuous).finite_of_discrete
  have hz := hfin.isCompact_biUnion (fun a _ => hb.isCompact_biUnion
    (fun c _ => hcos (a - c)))
  have hx := (f.hasCompactSupport.isCompact.prod hz).image
    (show Continuous (fun q : G × Z => ((i q.2)⁻¹ * q.1, q.2)) from
      ((hi.comp continuous_snd).inv.mul continuous_fst).prodMk continuous_snd)
  refine ⟨⟨fun q => b (C.height q.1) * f (i q.2 * q.1), ?_, ?_⟩, fun _ _ => rfl⟩
  · have h₁ : IsLocallyConstant (fun q : G × Z => b (C.height q.1)) :=
      fun U => ((hH.comp b) U).preimage continuous_fst
    have h₂ : IsLocallyConstant (fun q : G × Z => f (i q.2 * q.1)) :=
      fun U => (f.property.1 U).preimage ((hi.comp continuous_snd).mul continuous_fst)
    exact h₁.comp₂ h₂ (· * ·)
  · apply HasCompactSupport.intro hx
    rintro ⟨x, z⟩ hn
    by_contra h
    obtain ⟨hb', hf⟩ := mul_ne_zero_iff.mp h
    apply hn
    refine ⟨(i z * x, z), ⟨subset_tsupport _ hf, ?_⟩, by simp⟩
    refine Set.mem_iUnion₂.mpr ⟨C.height (i z * x), ⟨_, subset_tsupport _ hf, rfl⟩,
      Set.mem_iUnion₂.mpr ⟨C.height x, hb', ?_⟩⟩
    change k z = C.height (i z * x) - C.height x
    rw [eq_sub_iff_add_eq]
    unfold k HeightChart.height
    rw [hmul, add_left_comm]

private theorem character_distribution {Z : Type} [TopologicalSpace Z] [MeasurableSpace Z]
    [BorelSpace Z] (dz : Measure Z) [IsFiniteMeasureOnCompacts dz] (χ : Z → ℂ)
    (hc : Continuous χ) :
    ∃ J : HarmonicAnalysis.Distribution Z, ∀ f, J f = ∫ z, f z * χ z ∂dz := by
  have hi (f : SchwartzBruhat Z) : Integrable (fun z => f z * χ z) dz :=
    (f.continuous.mul hc).integrable_of_hasCompactSupport f.hasCompactSupport.mul_right
  refine ⟨{ toFun := fun f => ∫ z, f z * χ z ∂dz, map_add' := ?_, map_smul' := ?_ },
    fun _ => rfl⟩
  · intro f h
    change (∫ z, (f z + h z) * χ z ∂dz) = _
    simp only [add_mul, integral_add (hi f) (hi h)]
  · intro c f
    change (∫ z, c * f z * χ z ∂dz) = c * _
    simp only [mul_assoc, integral_const_mul]

end CentralTower

open CentralTower

set_option maxHeartbeats 1400000 in
theorem twistedCentralSlice : TwistedCentralSliceStatement.{w} := by
  intro F _ _ _ _ _ Y N _ _ B D S H A g u b hb
  let f : SchwartzBruhat (rationalPoints (B.V g).J) := A.lift g u
  let C := twistedHeight (B.V g).φ
  let i : B.Z →* rationalPoints (B.V g).J :=
    (B.levi g).L.chart.i.toMonoidHom.comp B.center
  have hi : Continuous i := (B.levi g).L.chart.i.continuous.comp
    ((show Continuous Y.E.includeCenter from continuous_rationalPointMap F Y.E.i.hom.hom).comp
      B.e.continuous)
  obtain ⟨K, hK⟩ := product_test C i hi (A.kernel g) f b hb
  obtain ⟨J, hj⟩ := character_distribution B.dz (fun z => (B.χ z : ℂ))
    (Y.S.continuous.comp B.e.continuous)
  refine ⟨J.partialApplySnd K, ?_, ?_⟩
  · intro x
    have hu : A.proj g f = u := ((A.relations g).1 u).choose_spec
    rw [Distribution.partialApplySnd_apply, hj, ← hu, A.formula, ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    rw [SchwartzBruhat.sliceSnd_apply, hK, mul_assoc]
    rfl
  · intro p
    let T : HarmonicAnalysis.Distribution (rationalPoints (B.V g).J) :=
      (D.row S p g).comp (B.W g).space.tests.classOf
    change T (J.partialApplySnd K) = _
    rw [← Distribution.tensor_apply, Distribution.tensor_fubini, hj, Laws.average,
      ← integral_const_mul]
    apply integral_congr_ae
    filter_upwards with z
    rw [Distribution.partialApplyFst_apply, ← mul_assoc]
    apply congrArg (· * (B.χ z : ℂ))
    have hslice : SchwartzBruhat.sliceFst K z =
        C.compactCut b (B.translate g z⁻¹ f) := by
      apply Hecke.TestFunction.ext
      intro x
      rw [SchwartzBruhat.sliceFst_apply, hK]
      change _ = b (C.height x) * f ((i z⁻¹)⁻¹ * x)
      rw [map_inv, inv_inv]
    rw [hslice]
    have hcut := ((twistedRecursion D S H).2.1 p).2.2.2 g b (B.translate g z⁻¹ f)
    have ht := covariance A p z⁻¹ g f
    rw [inv_inv] at ht
    exact hcut.trans (congrArg (b (imageHeight B.levi p g) * ·) ht)

end Langlands.Stabilization.Local.Twisted
