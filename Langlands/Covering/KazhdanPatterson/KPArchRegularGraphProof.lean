import Langlands.Covering.KazhdanPatterson.KPArchRegularGraphStatement
import Langlands.Covering.KazhdanPatterson.KPArchRegularApproximationProof
import Langlands.Covering.KazhdanPatterson.KPArchMatrixChartProof

/-! # Linearity and approximation for the graph of regular transfer -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option synthInstance.maxHeartbeats 240000
set_option maxRecDepth 8192
set_option backward.isDefEq.respectTransparency false
namespace Langlands.KazhdanPatterson
open Langlands.Global Langlands.Global.ArchimedeanGL Langlands.Analysis KPArchRadial JacquetLanglands
open BaseChange KTheory NumberField _root_.MeasureTheory Filter
open scoped Classical Real _root_.Topology Manifold ContDiff Matrix.Norms.Operator
attribute [local instance] trivialCoefficientAction

private theorem change_atlas {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F]
    [FiniteDimensional ℝ F] {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [ChartedSpace E G] [LieGroup 𝓘(ℝ, E) ∞ G]
    [ChartedSpace F G] [LieGroup 𝓘(ℝ, F) ∞ G]
    {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A] [CompleteSpace A]
    (q : G →* Aˣ) (hq : IsLocalHomeomorph q) (b : G → ℂ)
    (hb : ContMDiff 𝓘(ℝ, E) 𝓘(ℝ, ℂ) ∞ b) : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, ℂ) ∞ b := by
  obtain ⟨s, ho, h1, hs⟩ := hq.isLocallyInjective 1
  have hi : ∃ s ∈ 𝓝 (1 : G), Set.InjOn q s := ⟨s, ho.mem_nhds h1, hs⟩
  have h : ContMDiff 𝓘(ℝ, F) 𝓘(ℝ, E) ∞ (@id G) :=
    (kpArchMatrixChart (E := E) q hq.continuous hi id continuous_id).mpr
      ((kpArchMatrixChart (E := F) (F := F) q hq.continuous hi id continuous_id).mp contMDiff_id)
  exact hb.comp h

/-- The regular transfer relation is a complex submodule for every Lie group atlas. -/
theorem kpArchRegularGraph : KPArchRegularGraphStatement := by
  intro K _ _ n _ hζ C
  let := C.topology
  have := C.group
  let := C.datum.adelicTopology
  have := C.datum.adelic_isTopologicalGroup C.levels
  intro Γ p j E _ _ _ _ _ T anti reg
  let S := SmoothCompactKernel K 2
  let M : Submodule ℂ (T × S) := {
    carrier := {z | anti z.1 ∧ reg z.1 ∧ z.2.val.val = kpArchRegularPullback C z.1.val}
    zero_mem' := by
      refine ⟨fun a x => ?_, fun x hx => ?_, ?_⟩
      · change (0 : ℂ) = _ * 0
        rw [mul_zero]
      · change x ∈ tsupport (0 : Γ → ℂ) at hx
        simp at hx
      · funext g
        change (0 : ℂ) = _ * 0
        rw [mul_zero]
    add_mem' := by
      rintro ⟨b, u⟩ ⟨d, v⟩ ⟨hb, hbr, hu⟩ ⟨hd, hdr, hv⟩
      refine ⟨fun a x => ?_, fun x hx => ?_, ?_⟩
      · change b.val (j a * x) + d.val (j a * x) = (C.ε.val a : ℂ)⁻¹ * (b.val x + d.val x)
        rw [hb a x, hd a x, mul_add]
      · rcases tsupport_add b.val d.val hx with h | h
        · exact hbr x h
        · exact hdr x h
      · change u.val.val + v.val.val = kpArchRegularPullback C (b.val + d.val)
        dsimp only at hu hv
        rw [hu, hv]
        funext g
        simp only [kpArchRegularPullback, Pi.add_apply, mul_add]
    smul_mem' := by
      rintro c ⟨b, u⟩ ⟨hb, hbr, hu⟩
      refine ⟨fun a x => ?_, fun x hx => ?_, ?_⟩
      · change c * b.val (j a * x) = (C.ε.val a : ℂ)⁻¹ * (c * b.val x)
        rw [hb a x, mul_left_comm]
      · exact hbr x (tsupport_smul_subset_right (fun _ => c) b.val hx)
      · change c • u.val.val = kpArchRegularPullback C (c • b.val)
        dsimp only at hu
        rw [hu]
        funext g
        simp only [kpArchRegularPullback, Pi.smul_apply, smul_eq_mul, mul_left_comm]
  }
  obtain ⟨hc, ht, -, -, -⟩ := kpPureArchimedeanCover K n 2 _ C.datum C.levels C.proj
  have : LocallyCompactSpace Γ := hc.locallyCompactSpace
  obtain ⟨hq, hLie, happrox⟩ := (kpArchRegularApproximation K n hζ C).2
  let A := ArchimedeanMatrix K 2
  let q := (archimedeanGLCoordinates K 2).toMonoidHom.comp p
  let : ChartedSpace A Γ := hq.liftedChartedSpace
  have : LieGroup 𝓘(ℝ, A) ∞ Γ := hLie
  let lift : T → ManifoldTestFunction 𝓘(ℝ, A) Γ := fun b =>
    ⟨b.val, change_atlas (E := E) (F := A) (A := A) q hq b.val b.contMDiff, b.hasCompactSupport⟩
  let lower : ManifoldTestFunction 𝓘(ℝ, A) Γ → T := fun b =>
    ⟨b.val, change_atlas (E := A) (F := E) (A := A) q hq b.val b.contMDiff, b.hasCompactSupport⟩
  refine ⟨M, fun _ _ => Iff.rfl, ?_, ?_⟩
  · intro b hb hr
    obtain ⟨_, _, _, htest⟩ := kpArchRegularSmooth K n hζ C
    obtain ⟨u, hu⟩ := htest b.val (lift b).contMDiff b.hasCompactSupport hr
    refine ⟨u, ⟨hb, hr, hu⟩, fun v hv => ?_⟩
    exact Subtype.ext (Subtype.ext (hv.2.2.trans hu.symm))
  · intro b hb
    obtain ⟨d, u, hd, htend⟩ := happrox (lift b) hb
    refine ⟨lower ∘ d, u, fun m => ?_, htend⟩
    obtain ⟨hval, ha, hs, hr, hu, hpow⟩ := hd m
    exact ⟨⟨ha, hr, hu⟩, hs, hval, hpow⟩

end Langlands.KazhdanPatterson
