import Langlands.Endoscopy.Tempered.IsometryExponentialStatement
import Langlands.HarmonicAnalysis.UnitConjugation.ExponentialChart
import Mathlib.Analysis.Normed.Ring.Units

/-! # Restriction of the exponential to an isometry group -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Tempered
open Filter NormedSpace HarmonicAnalysis.UnitConjugation

namespace IsometryExp

private theorem lift_chart {X Y A : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [TopologicalSpace A] [Nonempty X] [Nonempty Y]
    {i : X → A} {j : Y → A} (hi : Topology.IsEmbedding i) (hj : Topology.IsEmbedding j)
    (e : OpenPartialHomeomorph A A)
    (h : ∀ z ∈ e.source, e z ∈ Set.range j ↔ z ∈ Set.range i) :
    ∃ f : OpenPartialHomeomorph X Y, f.source = i ⁻¹' e.source ∧
      ∀ x ∈ f.source, j (f x) = e (i x) := by
  let f (x : X) := Function.invFun j (e (i x))
  let g (y : Y) := Function.invFun i (e.symm (j y))
  have hf (x : X) (hx : i x ∈ e.source) : j (f x) = e (i x) :=
    Function.invFun_eq ((h _ hx).mpr (Set.mem_range_self x))
  have hg (y : Y) (hy : j y ∈ e.target) : i (g y) = e.symm (j y) := by
    apply Function.invFun_eq
    apply (h _ (e.map_target hy)).mp
    rw [e.right_inv hy]
    exact Set.mem_range_self y
  have hfs (x : X) (hx : i x ∈ e.source) : j (f x) ∈ e.target :=
    (hf x hx).symm ▸ e.map_source hx
  have hgs (y : Y) (hy : j y ∈ e.target) : i (g y) ∈ e.source :=
    (hg y hy).symm ▸ e.map_target hy
  let E : OpenPartialHomeomorph X Y := {
    toFun := f
    invFun := g
    source := i ⁻¹' e.source
    target := j ⁻¹' e.target
    map_source' := fun {x} hx => hfs x hx
    map_target' := fun {y} hy => hgs y hy
    left_inv' := by
      intro x hx
      apply hi.injective
      rw [hg _ (hfs x hx), hf x hx, e.left_inv hx]
    right_inv' := by
      intro y hy
      apply hj.injective
      rw [hf _ (hgs y hy), hg y hy, e.right_inv hy]
    continuousOn_toFun := hj.continuousOn_iff.mpr
      ((e.continuousOn.comp hi.continuous.continuousOn (fun _ hx => hx)).congr hf)
    continuousOn_invFun := hi.continuousOn_iff.mpr
      ((e.symm.continuousOn.comp hj.continuous.continuousOn (fun _ hy => hy)).congr hg)
    open_source := e.open_source.preimage hi.continuous
    open_target := e.open_target.preimage hj.continuous }
  exact ⟨E, rfl, hf⟩

variable {F : Type} [NontriviallyNormedField F] [CharZero F]
  {A : Type} [NormedRing A] [NormedAlgebra F A] [CompleteSpace A]

omit [CompleteSpace A] in
private theorem gram_rel (Q : Aˣ) (x y : A) :
    x * Q.val = Q.val * y ↔ (Q⁻¹).val * x * Q.val = y := by
  rw [mul_assoc]
  constructor
  · intro h
    rw [h, ← mul_assoc, Units.inv_mul, one_mul]
  · intro h
    rw [← h, ← mul_assoc, Units.mul_inv, one_mul]

private theorem map_exp (τ : A →L[F] A) (h1 : τ 1 = 1)
    (hm : ∀ x y, τ (x * y) = τ y * τ x) (z : A)
    (hz : z ∈ Metric.eball 0 (expSeries F A).radius)
    (ht : τ z ∈ Metric.eball 0 (expSeries F A).radius) : τ (exp z) = exp (τ z) := by
  have hp (n : ℕ) : τ (z ^ n) = τ z ^ n := by
    induction n with
    | zero => simpa using h1
    | succ n ih => rw [pow_succ, hm, ih, pow_succ']
  have h := (expSeries_hasSum_exp_of_mem_ball' z hz).map τ τ.continuous
  simp only [Function.comp_def, map_smul, hp] at h
  exact h.unique (expSeries_hasSum_exp_of_mem_ball' _ ht)

omit [CharZero F] [CompleteSpace A] in
private theorem preserves_iff (Q : Aˣ) (σ : A →L[F] A)
    (e : OpenPartialHomeomorph A A) (he : ∀ z, e z = exp z - 1) (z : A)
    (hn : -z ∈ e.source) (ha : (Q⁻¹).val * σ z * Q.val ∈ e.source)
    (hmap : (Q⁻¹).val * σ (exp z) * Q.val = exp ((Q⁻¹).val * σ z * Q.val))
    (hinv : exp z * exp (-z) = 1) (hinv' : exp (-z) * exp z = 1) :
    σ (exp z) * Q.val * exp z = Q.val ↔ σ z * Q.val + Q.val * z = 0 := by
  have hiff : σ (exp z) * Q.val * exp z = Q.val ↔
      σ (exp z) * Q.val = Q.val * exp (-z) := by
    constructor
    · intro h
      have ht := congrArg (· * exp (-z)) h
      rwa [mul_assoc _ (exp z), hinv, mul_one] at ht
    · intro h
      rw [h, mul_assoc, hinv', mul_one]
  rw [hiff, gram_rel, hmap, add_eq_zero_iff_eq_neg, ← mul_neg, gram_rel]
  exact ⟨fun h => e.injOn ha hn (by rw [he, he, h]), fun h => congrArg exp h⟩

end IsometryExp
open IsometryExp

/-- Exponential coordinates in an isometry group near the identity. -/
theorem isometryExponential : IsometryExponentialStatement := by
  intro F _ _ _ A _ _ _ Q σ L G h1 hm hL hG
  let τ : A →L[F] A := {
    toLinearMap := (LinearMap.mulLeftRight F ((Q⁻¹).val, Q.val)).comp σ.toLinearMap
    cont := (continuous_const.mul σ.continuous).mul continuous_const }
  have ht1 : τ 1 = 1 := by
    change (Q⁻¹).val * σ 1 * Q.val = 1
    rw [h1, mul_one, Units.inv_mul]
  have htm (x y : A) : τ (x * y) = τ y * τ x := by
    change (Q⁻¹).val * σ (x * y) * Q.val =
      (Q⁻¹).val * σ y * Q.val * ((Q⁻¹).val * σ x * Q.val)
    rw [hm, mul_assoc _ Q.val, ← mul_assoc Q.val, ← mul_assoc Q.val, Units.mul_inv, one_mul]
    simp only [mul_assoc]
  have hiu : Topology.IsEmbedding (Units.val : Aˣ → A) := Units.isOpenEmbedding_val.isEmbedding
  rw [Filter.Eventually, hiu.isInducing.nhds_eq_comap, mem_comap] at hG
  obtain ⟨U, hU, hG⟩ := hG
  obtain ⟨W, hw, hwo, hw1⟩ := mem_nhds_iff.mp hU
  obtain ⟨e, he0, _, hW, hdom, he⟩ :=
    exponentialChart (F := F) (A := A) ((· + 1) ⁻¹' W)
      (hwo.preimage (continuous_id.add continuous_const)) (by simpa using hw1)
  have hn : ∀ᶠ z : A in 𝓝 0, -z ∈ e.source :=
    continuous_neg.continuousAt (e.open_source.mem_nhds (by simpa using he0))
  have ha : ∀ᶠ z : A in 𝓝 0, τ z ∈ e.source :=
    τ.continuous.continuousAt (e.open_source.mem_nhds (by simpa using he0))
  obtain ⟨V, hV, ho, h0⟩ := mem_nhds_iff.mp (hn.and ha)
  let E := e.restrOpen V ho
  let i : L → A := Subtype.val
  let j (g : G) := g.val.val - 1
  have hi : Topology.IsEmbedding i := Topology.IsEmbedding.subtypeVal
  have hj : Topology.IsEmbedding j :=
    (Homeomorph.subRight (1 : A)).isEmbedding.comp (hiu.comp Topology.IsEmbedding.subtypeVal)
  have hr (z : A) (hz : z ∈ E.source) : E z ∈ Set.range j ↔ z ∈ Set.range i := by
    obtain ⟨hz, hV'⟩ := (show z ∈ e.source ∩ V from hz)
    obtain ⟨hn', ha'⟩ := hV hV'
    have hinv : exp z * exp (-z) = 1 := by
      refine (exp_add_of_commute_of_mem_ball (Commute.refl z).neg_right
        (hdom hz) (hdom hn')).symm.trans ?_
      simp
    have hinv' : exp (-z) * exp z = 1 := by
      refine (exp_add_of_commute_of_mem_ball (Commute.refl z).neg_left
        (hdom hn') (hdom hz)).symm.trans ?_
      simp
    let u : Aˣ := ⟨exp z, exp (-z), hinv, hinv'⟩
    have huz : u.val ∈ U := by
      have h : e z + 1 ∈ W := hW (e.map_source hz)
      rw [he, sub_add_cancel] at h
      exact hw h
    have hiff := preserves_iff Q σ e he z hn' ha'
      (IsometryExp.map_exp τ ht1 htm z (hdom hz) (hdom ha')) hinv hinv'
    have hu : u ∈ G ↔ z ∈ L := (hG (a := u) huz).trans (hiff.trans (hL z).symm)
    change e z ∈ Set.range j ↔ _
    rw [he]
    constructor
    · rintro ⟨g, hg⟩
      have heq : g.val = u := Units.ext (sub_left_inj.mp
        (show g.val.val - 1 = exp z - 1 from hg))
      exact ⟨⟨z, hu.mp (heq ▸ g.property)⟩, rfl⟩
    · rintro ⟨x, rfl⟩
      exact ⟨⟨u, hu.mpr x.property⟩, rfl⟩
  obtain ⟨f, hf, hf'⟩ := lift_chart hi hj E hr
  have hzero : 0 ∈ f.source := by
    rw [hf]
    exact ⟨he0, h0⟩
  have hval (x : L) (hx : x ∈ f.source) : (f x).val.val = exp x.val := by
    have ht : (f x).val.val - 1 = e x.val := hf' x hx
    rw [he] at ht
    exact sub_left_inj.mp ht
  refine ⟨f, hzero, Subtype.ext (Units.ext ?_), hval⟩
  rw [hval _ hzero]
  exact exp_zero

end Langlands.Endoscopy.Tempered
