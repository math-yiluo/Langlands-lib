import Langlands.Endoscopy.Generic.InvolutionExponential

/-! # Restricting equivariant exponential coordinates to the fixed group -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open NormedSpace _root_.Topology HarmonicAnalysis.UnitConjugation
universe g h w m t
namespace InvolutionExponential

section Series
variable {F : Type} [NontriviallyNormedField F] [CharZero F]
  {A : Type w} [NormedRing A] [NormedAlgebra F A] [CompleteSpace A]

private theorem reflect (σ : A →L[F] A) (hs : σ 1 = 1)
    (hm : ∀ x y, σ (x * y) = σ y * σ x) {x y : A}
    (hx : x ∈ Metric.eball 0 (expSeries F A).radius)
    (hy : y ∈ Metric.eball 0 (expSeries F A).radius)
    (h : σ x = -y) : σ (exp x) * exp y = 1 := by
  have hn : -y ∈ Metric.eball (0 : A) (expSeries F A).radius := by
    rw [Metric.mem_eball, ← neg_zero, edist_neg_neg]
    exact hy
  have hp (n : ℕ) : σ (x ^ n) = (-y) ^ n := by
    induction n with
    | zero => simpa using hs
    | succ n ih => rw [pow_succ, hm, ih, h, pow_succ']
  have hsum := (expSeries_hasSum_exp_of_mem_ball' x hx).map σ σ.continuous
  simp only [Function.comp_def, map_smul, hp] at hsum
  rw [hsum.unique (expSeries_hasSum_exp_of_mem_ball' _ hn),
    ← exp_add_of_commute_of_mem_ball (Commute.neg_left (Commute.refl y)) hn hy,
    neg_add_cancel, exp_zero]

private theorem conjugate {x y a : A} (hx : x ∈ Metric.eball 0 (expSeries F A).radius)
    (hy : y ∈ Metric.eball 0 (expSeries F A).radius)
    (h : SemiconjBy a x y) : a * exp x = exp y * a := by
  have hl := (expSeries_hasSum_exp_of_mem_ball' x hx).mul_left a
  have hr := (expSeries_hasSum_exp_of_mem_ball' y hy).mul_right a
  have hp (n : ℕ) : a * x ^ n = y ^ n * a := h.pow_right n
  simp only [mul_smul_comm, hp] at hl
  simp only [smul_mul_assoc] at hr
  exact hl.unique hr

end Series

private theorem fixed {M : Type m} [NormedAddCommGroup M] [IsAddTorsionFree M]
    {T : Type t} [NormedAddCommGroup T]
    {G : Type g} [Group G] [TopologicalSpace G] {H : Type h} [Group H] [TopologicalSpace H]
    (θ : MulAut G) (ι : H →* G) (hi : IsEmbedding ι)
    (hfix : ∀ g, θ g = g ↔ ∃ j, ι j = g)
    (e : OpenPartialHomeomorph (M × T) G) (he : 0 ∈ e.source) (he1 : e 0 = 1)
    (hrefl : ∀ y ∈ e.source, (-y.1,y.2) ∈ e.source ∧ θ (e y) = e (-y.1,y.2))
    (V : Set H) (hV : IsOpen V) (hv : 1 ∈ V) :
    ∃ f : OpenPartialHomeomorph T H, 0 ∈ f.source ∧ f 0 = 1 ∧ f.target ⊆ V ∧
      ∀ v ∈ f.source, (0,v) ∈ e.source ∧ ι (f v) = e (0,v) := by
  let p (v : T) : M × T := (0,v)
  have cp : Continuous p := continuous_const.prodMk continuous_id
  let a (v : T) := Function.invFun ι (e (p v))
  let b (j : H) := (e.symm (ι j)).2
  have ha (v : T) (hv : p v ∈ e.source) : ι (a v) = e (p v) := by
    apply Function.invFun_eq
    apply (hfix _).mp
    simpa [p] using (hrefl _ hv).2
  have hb (j : H) (hj : ι j ∈ e.target) : p (b j) = e.symm (ι j) := by
    obtain ⟨hu, hf⟩ := hrefl _ (e.map_target hj)
    rw [e.right_inv hj, (hfix _).mpr ⟨j, rfl⟩] at hf
    have h := e.injOn hu (e.map_target hj) (hf.symm.trans (e.right_inv hj).symm)
    exact Prod.ext (neg_eq_self.mp (congrArg Prod.fst h)).symm rfl
  have has (v : T) (hv : p v ∈ e.source) : ι (a v) ∈ e.target := by
    rw [ha v hv]
    exact e.map_source hv
  have hbs (j : H) (hj : ι j ∈ e.target) : p (b j) ∈ e.source := by
    rw [hb j hj]
    exact e.map_target hj
  let E : OpenPartialHomeomorph T H := {
    toFun := a
    invFun := b
    source := p ⁻¹' e.source
    target := ι ⁻¹' e.target
    map_source' := fun {v} h => has v h
    map_target' := fun {j} h => hbs j h
    left_inv' := by
      intro v h
      change (e.symm (ι (a v))).2 = v
      rw [ha v h, e.left_inv h]
    right_inv' := by
      intro j h
      apply hi.injective
      rw [ha _ (hbs j h), hb j h, e.right_inv h]
    continuousOn_toFun := hi.continuousOn_iff.mpr
      ((e.continuousOn.comp cp.continuousOn (fun _ h => h)).congr ha)
    continuousOn_invFun :=
      (e.symm.continuousOn.comp hi.continuous.continuousOn (fun _ h => h)).snd
    open_source := e.open_source.preimage cp
    open_target := e.open_target.preimage hi.continuous }
  have h0 : E 0 = 1 := hi.injective ((ha 0 he).trans (he1.trans (map_one ι).symm))
  refine ⟨(E.symm.restrOpen V hV).symm, ⟨he, ?_⟩, h0, fun _ h => h.2,
    fun v h => ⟨h.1, ha v h.1⟩⟩
  change E 0 ∈ V
  rwa [h0]

end InvolutionExponential

open InvolutionExponential

theorem involutionExponential : InvolutionExponentialStatement.{g,h,w,m,t} := by
  intro F _ _ _ M _ _ _ T _ _ _ A _ _ _ G _ _ H _ _ θ ι ρ i σ hr hi hfix hs hm ht hσ
  have hrad := exponentialPositiveRadius F A
  let Φ (y : M × T) := exp (i y)
  have hd : HasStrictFDerivAt Φ (i : (M × T) →L[F] A) 0 := by
    have hx : HasStrictFDerivAt exp (ContinuousLinearMap.id F A) (i 0) := by
      rw [map_zero]
      exact hasStrictFDerivAt_exp_zero_of_radius_pos hrad
    exact hx.comp 0 i.hasStrictFDerivAt
  let u := hd.toOpenPartialHomeomorph Φ
  let c := u.trans (hr.toOpenPartialHomeomorph ρ).symm
  have hu : 0 ∈ u.source := hd.mem_toOpenPartialHomeomorph_source
  have hu1 : u 0 = ρ 1 := by change exp (i 0) = ρ 1; simp
  have hc : 0 ∈ c.source := by
    unfold c
    rw [OpenPartialHomeomorph.trans_source,
      OpenPartialHomeomorph.symm_source, hr.toOpenPartialHomeomorph_target ρ]
    exact ⟨hu, ⟨1, hu1.symm⟩⟩
  let r (y : M × T) : M × T := (-y.1,y.2)
  have cr : Continuous r := continuous_fst.neg.prodMk continuous_snd
  have rr (y : M × T) : r (r y) = y := by simp [r]
  let W := c.source ∩ (i ⁻¹' Metric.eball 0 (expSeries F A).radius)
  have hW : IsOpen W := c.open_source.inter (Metric.isOpen_eball.preimage i.continuous)
  have hw : 0 ∈ W := by
    refine ⟨hc, ?_⟩
    simpa only [Set.mem_preimage, map_zero] using Metric.mem_eball_self (x := (0 : A)) hrad
  let e := c.restrOpen (W ∩ (r ⁻¹' W)) (hW.inter (hW.preimage cr))
  have he : 0 ∈ e.source := ⟨hc, hw, show r 0 ∈ W by simp only [r, Prod.fst_zero, neg_zero, Prod.snd_zero]; exact hw⟩
  have heρ (y) (hy : y ∈ e.source) : ρ (e y) = exp (i y) := by
    have h : y ∈ c.source := hy.1
    unfold c at h
    rw [OpenPartialHomeomorph.trans_source, OpenPartialHomeomorph.symm_source,
      hr.toOpenPartialHomeomorph_target ρ] at h
    exact hr.toOpenPartialHomeomorph_right_inv ρ (x := u y) h.2
  have he1 : e 0 = 1 := hr.injective (by rw [heρ 0 he, map_zero, exp_zero, map_one])
  have hrefl (y) (hy : y ∈ e.source) : r y ∈ e.source ∧ θ (e y) = e (r y) := by
    have hry : r y ∈ e.source := ⟨hy.2.2.1, hy.2.2, show r (r y) ∈ W by
      rw [rr]; exact hy.2.1⟩
    refine ⟨hry, (inv_mul_eq_one.mp (hr.injective ?_))⟩
    rw [map_mul, map_one, ← ht, heρ y hy, heρ _ hry]
    exact InvolutionExponential.reflect σ hs hm hy.2.1.2 hry.2.1.2 (hσ y)
  refine ⟨e, he, he1, fun y hy => ⟨heρ _ hy, hrefl _ hy⟩, ?_, ?_⟩
  · intro g y hy w hw h
    have hsc : SemiconjBy (ρ g) (i y) (i w) := by
      change ρ g * i y = i w * ρ g
      rw [h, mul_assoc _ (ρ g⁻¹), ← map_mul, inv_mul_cancel, map_one, mul_one]
    apply eq_mul_inv_iff_mul_eq.mpr
    apply hr.injective
    rw [map_mul, map_mul, heρ w hw, heρ y hy]
    exact (conjugate hy.2.1.2 hw.2.1.2 hsc).symm
  · have := HasUniqueDiv.of_isTorsionFree F M
    exact InvolutionExponential.fixed θ ι hi hfix e he he1 hrefl

end Langlands.Endoscopy.Generic
