import Langlands.Stabilization.Ordinary.Local.CentralOrbitalDetection

/-! # Central translation and detection on invariant and stable tests -/

noncomputable section
open CategoryTheory Filter Topology MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Endoscopy Langlands.Endoscopy.Global
open Langlands.Stabilization.Geometric Langlands.GroupScheme
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted
open Langlands.Endoscopy.Weighted.OrbitalGerm

set_option autoImplicit false
universe s

namespace Langlands.Stabilization.Ordinary.Local

attribute [local instance] Component.pointTopology
attribute [local instance high] TwistedSpace.quotientMeasurableSpace

variable {F : Type} [Field F] [NumberField F] {v : Place F} {H : LocalTestData v}
  (m : H.Measures) (hc : m.Converges)

private theorem shift_geometric {i : H.I} (z x y : (H.C i).points)
    (hz : ∀ w, Commute (baseChangeSectionHom (toAlgebraicClosure (AtPlace F v)) (H.C i).G z) w) :
    geometricConjugate (Iso.refl (H.C i).G) (z * x) (z * y) ↔
      geometricConjugate (Iso.refl (H.C i).G) x y := by
  let b := toAlgebraicClosure (AtPlace F v)
  let B := baseChangeSectionHom b (H.C i).G
  let e := rationalPoints.mapEquiv ((GroupScheme.baseChange b).mapIso (Iso.refl (H.C i).G))
  unfold geometricConjugate
  refine exists_congr fun w => ?_
  change w⁻¹ * B (z * x) * e w = B (z * y) ↔ w⁻¹ * B x * e w = B y
  rw [map_mul, map_mul, ← mul_assoc, ← (show Commute (B z) w⁻¹ from hz _).eq,
    mul_assoc, mul_assoc, mul_left_cancel_iff, mul_assoc]

private theorem shift_classical (hm : m.Coherent) {i : H.I} {a b : H.Reg i}
    (z x : (H.C i).points) (hz : ∀ y, Commute z y)
    (he : z * (x⁻¹ * a.val * x) = b.val) (f : H.Test) :
    m.classical hc ⟨i, b⟩ f = shiftedIntegral m i a f z := by
  obtain ⟨e, hp, eq⟩ := hm i a b z x hz he
  change (∫ q, H.restrictOrbit i b f q ∂m.quotient i b) = _
  rw [← hp.integral_comp' (H.restrictOrbit i b f)]
  unfold shiftedIntegral
  congr 1
  funext q
  induction q using Quotient.inductionOn with
  | h y =>
    rw [eq, LocalTestData.restrictOrbit_apply, ← he]
    change _ = H.eval i (z * (y⁻¹ * a.val * y)) f
    congr 2
    rw [← mul_assoc _ z, ← (hz _).eq]
    group

private theorem shift_stable (hm : m.Coherent) {i : H.I} {a b : H.Reg i}
    (z : (H.C i).points) (hz : ∀ y, Commute z y)
    (hgeom : ∀ w, Commute (baseChangeSectionHom (toAlgebraicClosure (AtPlace F v)) (H.C i).G z) w)
    (he : z * a.val = b.val) (f : H.Test) (S : H.Representatives i a)
    (T : H.Representatives i b) :
    (∑ t ∈ T.reps, m.classical hc ⟨i, t⟩ f) =
      ∑ r ∈ S.reps, shiftedIntegral m i r f z := by
  have cover (r) (hr : r ∈ S.reps) :=
    T.covers (z * r.val) (by rw [← he, shift_geometric z _ _ hgeom]; exact S.stable r hr)
  choose t ht x hx using cover
  have comm (y u : (H.C i).points) : z * (y⁻¹ * u * y) = y⁻¹ * (z * u) * y := by
    rw [← mul_assoc, ← mul_assoc, (hz _).eq, mul_assoc _ z]
  symm
  apply Finset.sum_bij t ht
  · intro r hr u hu eq
    apply S.unique r hr u hu ((x r hr)⁻¹ * x u hu)
    apply mul_left_cancel (a := z)
    rw [comm, ← hx r hr, ← hx u hu, eq]
    group
  · intro u hu
    have h := T.stable u hu
    rw [← he] at h
    have hg := (shift_geometric (H := H) (i := i) z a.val (z⁻¹ * u.val) hgeom).mp
      (by rwa [mul_inv_cancel_left])
    obtain ⟨r, hr, y, hy⟩ := S.covers _ hg
    refine ⟨r, hr, T.unique _ (ht r hr) _ hu (x r hr * y) ?_⟩
    rw [mul_inv_rev, ← mul_assoc, mul_assoc y⁻¹, mul_assoc y⁻¹, hx, ← comm, hy,
      mul_inv_cancel_left]
  · intro r hr
    symm
    apply shift_classical m hc hm z (x r hr)⁻¹ hz
    rw [comm, ← hx r hr]
    group

private theorem finite_shift {w : FinitePlace F} (A : LocalTestData (Sum.inr w : Place F))
    (M : A.Measures) (i : A.I) (f : A.Test) :
    ∀ᶠ z in 𝓝 (1 : (A.C i).points), ∀ y, A.eval i (z * y) f = A.eval i y f := by
  let _ := M.topological i
  have hl : IsLocallyConstant (fun x => A.eval i x f) := (f i).property.1
  obtain ⟨K, hK, hs⟩ := (f i).property.2.2
  have hk : ∀ᶠ z in 𝓝 (1 : (A.C i).points), ∀ y ∈ K, A.eval i (z * y) f = A.eval i y f := by
    apply hK.eventually_forall_of_forall_eventually
    intro y _
    have ht : Tendsto (fun p : (A.C i).points × (A.C i).points => p.1 * p.2)
        (𝓝 (1, y)) (𝓝 y) := by
      simpa only [one_mul] using continuous_mul.tendsto ((1 : (A.C i).points), y)
    filter_upwards [ht.eventually (hl.eventually_eq y),
      (continuous_snd.tendsto ((1 : (A.C i).points), y)).eventually
        (hl.eventually_eq y)] with p h₁ h₂
    exact h₁.trans h₂.symm
  have hsupp : ∀ᶠ z in 𝓝 (1 : (A.C i).points), ∀ y, A.eval i y f ≠ 0 →
      A.eval i (z * y) f = A.eval i y f := by
    filter_upwards [hk] with z hz y hy
    obtain ⟨a, ha⟩ := hs y hy
    have eq := hz _ ha
    rw [← mul_assoc, ← (A.central i a z).eq, mul_assoc, A.eval_central, A.eval_central] at eq
    exact mul_left_cancel₀ (Units.ne_zero _) eq
  have hi : Tendsto Inv.inv (𝓝 (1 : (A.C i).points)) (𝓝 1) := by
    simpa using (continuous_inv.tendsto (1 : (A.C i).points))
  filter_upwards [hsupp, hi.eventually hsupp] with z hz hinv y
  by_cases hy : A.eval i y f = 0
  · by_cases hh : A.eval i (z * y) f = 0
    · exact hh.trans hy.symm
    simpa using (hinv _ hh).symm
  exact hz y hy

private theorem detects_of_open (A : Tests.{0,0}) {Y : Type s} [TopologicalSpace Y]
    (p : A.Index → Y) (R : Set A.Index) (c : Y)
    (h : ∀ f : A.Test, ∀ W : Set Y, IsOpen W →
      (∀ j, p j ∈ W → j ∈ R → A.orbital j f = 0) →
      ∀ j, p j ∈ W → A.orbital j f = 0) :
    Detects A (classFilter p c) R := by
  intro g hg
  obtain ⟨f, rfl⟩ := A.kernel.mkQ_surjective g
  obtain ⟨V, hV, hsub⟩ := mem_comap.mp hg
  obtain ⟨W, hwv, hw, hcw⟩ := mem_nhds_iff.mp hV
  exact mem_comap.mpr ⟨W, hw.mem_nhds hcw, fun {j} hj =>
    h f W hw (fun k hk => hsub (show k ∈ p ⁻¹' V from hwv hk)) j hj⟩

theorem centralOrbitalDetection : CentralOrbitalDetectionStatement.{s} := by
  constructor
  · intro F _ _ v A M hc hm cont Y _ p R hR c
    have wt (i) (b : A.Reg i) : (A.weight i b : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (A.weight_pos i b).ne'
    constructor
    · apply detects_of_open
      rintro f W hw hsub ⟨i, a⟩ ha
      change A.Test at f
      change ∀ j : A.Index, p j ∈ W → j ∈ R → M.normalized hc j f = 0 at hsub
      change M.normalized hc ⟨i, a⟩ f = 0
      rw [M.normalized_apply, shift_classical M hc hm (a := a) 1 1
        (fun _ => Commute.one_left _) (by simp)]
      apply mul_eq_zero_of_right
      by_contra hn
      obtain ⟨z, hz, hcomm, _, b, he, hb, hv⟩ :=
        hR i a _ ((cont i a f).eventually_ne hn) W (hw.mem_nhds ha)
      have hzero := hsub ⟨i, b⟩ hv hb
      rw [M.normalized_apply, shift_classical M hc hm (a := a) z 1 hcomm (by simpa using he)] at hzero
      exact hz ((mul_eq_zero.mp hzero).resolve_left (wt i b))
    · intro T
      apply detects_of_open
      rintro f W hw hsub ⟨i, a⟩ ha
      change A.Test at f
      change ∀ j : A.Index, p j ∈ W → j ∈ R → M.stable hc (T j.1 j.2) f = 0 at hsub
      have eval (b : A.Reg i) : M.stable hc (T i b) f =
          (A.weight i b : ℂ) * ∑ r ∈ (T i b).reps, M.classical hc ⟨i, r⟩ f := by
        simp only [LocalTestData.Measures.stable, LocalTestData.Measures.stableClassical,
          LinearMap.smul_apply, smul_eq_mul, LinearMap.sum_apply]
      change M.stable hc (T i a) f = 0
      rw [eval, shift_stable M hc hm 1 (fun _ => Commute.one_left _)
        (by simp [Commute]) (one_mul a.val) f (T i a) (T i a)]
      apply mul_eq_zero_of_right
      by_contra hn
      have hs : ContinuousAt (fun z => ∑ r ∈ (T i a).reps, shiftedIntegral M i r f z) 1 :=
        tendsto_finsetSum _ fun r _ => cont i r f
      obtain ⟨z, hz, hcomm, hgeom, b, he, hb, hv⟩ :=
        hR i a _ (hs.eventually_ne hn) W (hw.mem_nhds ha)
      have hzero : M.stable hc (T i b) f = 0 := hsub ⟨i, b⟩ hv hb
      rw [eval, shift_stable M hc hm z hcomm hgeom he f (T i a) (T i b)] at hzero
      exact hz ((mul_eq_zero.mp hzero).resolve_left (wt i b))
  · intro F _ _ w A M
    refine ⟨finite_shift A M, ?_⟩
    intro i a f
    apply tendsto_const_nhds.congr'
    filter_upwards [finite_shift A M i f] with z hz
    unfold shiftedIntegral
    congr 1
    funext q
    induction q using Quotient.inductionOn with
    | h x =>
      change A.eval i (1 * (x⁻¹ * a.val * x)) f = A.eval i (z * (x⁻¹ * a.val * x)) f
      rw [one_mul, hz]

end Langlands.Stabilization.Ordinary.Local
