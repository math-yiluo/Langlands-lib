import Langlands.Stabilization.Descent.DescentEdges

/-! # Descent of the two parameter maps -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Stabilization.Descent

open Endoscopy.Data Endoscopy.Parameter Endoscopy.Principal

namespace DescentChart

variable {W : Type} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
  (R : DescentChart L)

private abbrev diff := TorusComplex.oneSub R.θ

private theorem diff_eq {x y : R.T} (h : R.q x = R.q y) : R.diff x = R.diff y := by
  have hm := (R.kerQ (x * y⁻¹)).mp (by rw [map_mul, map_inv, h, mul_inv_cancel])
  have he : R.θ (x * y⁻¹) = x * y⁻¹ := by
    apply R.faithful
    rw [R.twist, (connectedComponentIn_subset _ _ hm).2, mul_inv_cancel_right]
  have hd : R.diff (x * y⁻¹) = 1 := by
    change x * y⁻¹ * (R.θ (x * y⁻¹))⁻¹ = 1
    rw [he, mul_inv_cancel]
  rwa [map_mul, map_inv, mul_inv_eq_one] at hd

private theorem diff_act (w : W) (x : R.T) : R.diff (R.σ w x) = R.σ w (R.diff x) := by
  have h : R.θ (R.σ w x) = R.σ w (R.θ x) := by
    apply R.faithful
    rw [R.twist, R.action, R.action, R.twist, ← mul_assoc, ← mul_assoc, R.fixed]
    have h' := congrArg Inv.inv (R.fixed w)
    rw [mul_inv_rev, mul_inv_rev] at h'
    simp only [mul_assoc]
    rw [h']
  change R.σ w x * (R.θ (R.σ w x))⁻¹ = R.σ w (x * (R.θ x)⁻¹)
  rw [h, map_mul, map_inv]

private theorem ad_lift (w : W) {x : ComplexGL L.n} (hx : (x,w) ∈ L.group)
    {z : R.T} (hz : R.p z = 1) : x * R.j z * x⁻¹ = R.j (R.σ w z) := by
  have hd : (R.r w)⁻¹ * x ∈ L.dual := by
    change ((R.r w)⁻¹ * x, (1 : W)) ∈ L.group
    simpa only [Prod.mul_def, Prod.fst_inv, Prod.snd_inv, inv_mul_cancel] using
      L.group.mul_mem (L.group.inv_mem (R.above w)) hx
  have hc := Subgroup.mem_centralizer_iff.mp ((R.kerP z).mp hz).2 _ hd
  calc
    _ = R.r w * ((R.r w)⁻¹ * x * R.j z) * x⁻¹ := by group
    _ = _ := by rw [hc, R.action]; group

variable [IsTopologicalGroup R.A]

private theorem cycles (x : R.liftedCycles) : R.C.IsCycle (R.q ∘ x.val.1, R.p x.val.2) :=
  x.property

private theorem connecting_center (x : R.liftedCycles) (w : W) :
    R.p (R.connecting x.val w) = 1 := by
  have he : R.C.d (R.q (x.val.1 w)) = (R.p x.val.2)⁻¹ * R.C.act₁ w (R.p x.val.2) :=
    (R.cycles x).2.2 w
  change R.p (x.val.1 w * (R.θ (x.val.1 w))⁻¹ * x.val.2 * (R.σ w x.val.2)⁻¹) = 1
  rw [map_mul, map_inv, mul_inv_eq_one, map_mul, ← R.differential, he, R.actP, mul_comm _ (R.p _),
    mul_inv_cancel_left]

private theorem connecting_mul (x : R.liftedCycles) (w v : W) :
    R.connecting x.val (w * v) = R.connecting x.val w * R.σ w (R.connecting x.val v) := by
  have h : R.q (x.val.1 (w * v)) = R.q (x.val.1 w * R.σ w (x.val.1 v)) := by
    rw [map_mul, R.actQ]
    exact (R.cycles x).2.1 w v
  let t := x.val.1
  let s := x.val.2
  change R.diff (t (w * v)) * s * (R.σ (w * v) s)⁻¹ = R.diff (t w) * s * (R.σ w s)⁻¹ *
    R.σ w (R.diff (t v) * s * (R.σ v s)⁻¹)
  rw [R.diff_eq h, map_mul R.diff, R.diff_act, map_mul R.σ, MulAut.mul_apply, map_mul (R.σ w),
    map_mul (R.σ w), map_inv]
  dsimp only [t]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel

private theorem connecting_cocycle (g : R.A → ComplexGL L.n) (hg : Continuous g)
    (he : ∀ x, g (R.q x) = R.j (x * (R.θ x)⁻¹)) (x : R.liftedCycles) :
    IsCocycle L.toMatrixLGroup (R.obstruction x.val.1 x.val.2) := by
  change IsCocycle L.toMatrixLGroup (R.j ∘ R.connecting x.val)
  refine ⟨?_, fun w => (R.kerP _).mp (R.connecting_center x w), ?_⟩
  · have hc : Continuous (R.q ∘ x.val.1) := (R.continuous _).mp (R.cycles x).1
    have hfun : R.j ∘ R.connecting x.val = fun w => g (R.q (x.val.1 w)) * R.j x.val.2 *
        (R.r w * R.j x.val.2 * (R.r w)⁻¹)⁻¹ := by
      funext w
      rw [he, ← R.action, ← map_inv R.j, ← map_mul R.j, ← map_mul R.j]
      rfl
    rw [hfun]
    exact ((hg.comp hc).mul continuous_const).mul
      ((R.r.continuous.mul continuous_const).mul R.r.continuous.inv).inv
  · rintro ⟨y,w⟩ hy v
    simp only [Function.comp_apply, R.connecting_mul, map_mul,
      R.ad_lift w hy (R.connecting_center x v)]

private theorem classes (x y : R.liftedCycles) : R.parameter y = R.parameter x ↔
    ∃ b, R.project y.val = R.project x.val * R.C.boundary b := by
  rw [eq_comm]
  change (x : R.Parameters) = (y : R.Parameters) ↔ _
  rw [QuotientGroup.eq]
  change (∃ b, R.C.boundary b = R.project (x.val⁻¹ * y.val)) ↔ _
  simp only [map_mul, map_inv, eq_inv_mul_iff_mul_eq]
  exact exists_congr fun _ => eq_comm

private theorem boundary (x : R.liftedCycles) (hx : x ∈ R.liftedBoundaries) :
    ∃ b, R.p x.val.2 = R.C.d b ∧ ∃ z, R.p z = 1 ∧
      ∀ w, R.connecting x.val w = z * (R.σ w z)⁻¹ := by
  obtain ⟨b,hb⟩ := (show ∃ b, R.C.boundary b = R.project x.val from hx)
  have hs : R.p x.val.2 = R.C.d b := congrArg Prod.snd hb.symm
  refine ⟨b, hs, ?_⟩
  obtain ⟨a,rfl⟩ := R.ontoQ b
  have hd : R.p (R.diff a) = R.C.d (R.q a) := (R.differential a).symm
  refine ⟨x.val.2 * (R.diff a)⁻¹, by rw [map_mul, map_inv, hd, hs, mul_inv_cancel], ?_⟩
  intro w
  have hq : R.q (x.val.1 w) = R.q (a⁻¹ * R.σ w a) := by
    rw [map_mul, map_inv, R.actQ]
    exact congrFun (congrArg Prod.fst hb.symm) w
  change R.diff (x.val.1 w) * x.val.2 * (R.σ w x.val.2)⁻¹ = _
  rw [R.diff_eq hq, map_mul R.diff, map_inv R.diff, R.diff_act, map_mul (R.σ w), map_inv]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel

variable {ι : Type} {V : ι → Type} [∀ i, Group (V i)] [∀ i, TopologicalSpace (V i)]
  (f : ∀ i, V i →ₜ* W)

omit [IsTopologicalGroup R.A] in
private theorem local_iff (hz : center L.toMatrixLGroup ≤ R.j.range) (a c : W → R.T) :
    R.localClass f c = R.localClass f a ↔
      ∀ i, Cohomologous (L.toMatrixLGroup.weilPullback (f i).toMonoidHom)
        (R.j ∘ a ∘ f i) (R.j ∘ c ∘ f i) := by
  rw [eq_comm]
  change (a : (W → R.T) ⧸ R.localKernel f) = (c : (W → R.T) ⧸ R.localKernel f) ↔ _
  rw [QuotientGroup.eq]
  constructor
  · intro h i
    obtain ⟨z,hz',he⟩ := h i
    refine ⟨R.j z, by rw [center_weilPullback]; exact (R.kerP _).mp hz', ?_⟩
    rintro ⟨y,w⟩ hy
    have hm : (y,f i w) ∈ L.group := hy
    have hw : (a (f i w))⁻¹ * c (f i w) = z * (R.σ (f i w) z)⁻¹ := he w
    change R.j (c (f i w)) = R.j (a (f i w)) * (R.j z * (y * (R.j z)⁻¹ * y⁻¹))
    rw [inv_mul_eq_iff_eq_mul.mp hw, map_mul, map_mul, map_inv, ← R.ad_lift _ hm hz']
    group
  · intro h i
    obtain ⟨z,hz',he⟩ := h i
    rw [center_weilPullback] at hz'
    obtain ⟨t,rfl⟩ := hz hz'
    refine ⟨t,(R.kerP _).mpr hz',?_⟩
    intro w
    have hlocal := he (R.r (f i w),w) (R.above (f i w))
    change R.j (c (f i w)) = R.j (a (f i w)) *
      (R.j t * (R.r (f i w) * (R.j t)⁻¹ * (R.r (f i w))⁻¹)) at hlocal
    change (a (f i w))⁻¹ * c (f i w) = t * (R.σ (f i w) t)⁻¹
    apply R.faithful
    rw [map_mul, map_inv, map_mul, map_inv, R.action, hlocal]
    group

end DescentChart

theorem descentEdges : DescentEdgesStatement := by
  intro W _ _ L R _ ι V _ _ f S _ π hπ hz hg
  obtain ⟨g,hg,he⟩ := hg
  let first : R.liftedCycles →* S := π.comp (R.p.comp ((MonoidHom.snd _ _).comp
    R.liftedCycles.subtype))
  let second := (R.localClass f).comp (R.connecting.comp R.liftedCycles.subtype)
  have h₁ : R.liftedBoundaries ≤ first.ker := by
    intro x hx
    obtain ⟨b,hb,_⟩ := R.boundary x hx
    change π (R.p x.val.2) = 1
    rw [hb,hπ]
  have h₂ : R.liftedBoundaries ≤ second.ker := by
    intro x hx
    obtain ⟨_,_,z,hz',h⟩ := R.boundary x hx
    change (R.connecting x.val : (W → R.T) ⧸ R.localKernel f) = 1
    exact (QuotientGroup.eq_one_iff _).mpr (fun i => ⟨z,hz',fun w => h (f i w)⟩)
  refine ⟨R.classes, QuotientGroup.lift _ first h₁, QuotientGroup.lift _ second h₂, ?_⟩
  intro x
  refine ⟨rfl, ?_, rfl, R.connecting_cocycle g hg he x, fun a _ => R.local_iff f hz a _⟩
  intro w
  have h := hπ (R.q (x.val.1 w))
  have hw : R.C.d (R.q (x.val.1 w)) = (R.p x.val.2)⁻¹ * R.C.act₁ w (R.p x.val.2) :=
    (R.cycles x).2.2 w
  rw [hw, map_mul, map_inv, inv_mul_eq_one] at h
  exact h.symm

end Langlands.Stabilization.Descent
