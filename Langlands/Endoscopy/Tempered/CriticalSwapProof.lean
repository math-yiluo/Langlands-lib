import Langlands.Endoscopy.Tempered.CriticalSwapStatement
import Langlands.Stabilization.Coefficient.EvenGLFixedProof

/-! # Inner conjugations on the graph in the product dual -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.Tempered
open Data Parameter Langlands.Stabilization.Coefficient

universe u

/-- For a product twist, the square of the datum element need only
centralize the ambient dual. The inner modification of the two maps
is then determined by the coordinates of the datum. -/
theorem CriticalTrace.swapsOfSquare
    {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
    {a : W → ComplexGL L.n} (D : EndoscopicDatum L a)
    {n : ℕ} (e : (ComplexGL n × ComplexGL n) ≃* L.dual) (θ : MulAut (ComplexGL n))
    (he : Continuous e)
    (ht : ∀ x, L.twist * (e x).val * L.twist⁻¹ = (e (θ x.2, θ x.1)).val)
    (hc : ∀ x ∈ L.dual, D.s ^ 2 * x = x * D.s ^ 2) : CriticalTrace.Swaps D := by
  let f := L.dual.subtype.comp e.toMonoidHom
  obtain ⟨p, hp⟩ := e.surjective ⟨_, D.s_mem⟩
  have es : f p * L.twist = D.s := by
    have eq : f p = D.s * L.twist⁻¹ := congrArg Subtype.val hp
    rw [eq, inv_mul_cancel_right]
  let r := θ.trans (MulAut.conj p.1)
  let s := θ.trans (MulAut.conj p.2)
  change ∀ x, L.twist * f x * L.twist⁻¹ = f (θ x.2, θ x.1) at ht
  have act (x : ComplexGL n × ComplexGL n) :
      D.s * f x * D.s⁻¹ = f (r x.2, s x.1) := by
    calc
      _ = f p * (L.twist * f x * L.twist⁻¹) * (f p)⁻¹ := by rw [← es]; group
      _ = _ := by
        rw [ht, ← map_mul, ← map_inv, ← map_mul]
        rfl
  have inv (x : ComplexGL n) : r x = s.symm x := by
    apply s.injective
    rw [MulEquiv.apply_symm_apply]
    have h : D.s * (D.s * f (1, x) * D.s⁻¹) * D.s⁻¹ = f (1, x) := by
      calc
        _ = D.s ^ 2 * f (1, x) * (D.s ^ 2)⁻¹ := by simp only [pow_two, mul_inv_rev, mul_assoc]
        _ = _ := by rw [hc (f (1, x)) (e (1, x)).property, mul_inv_cancel_right]
    rw [act, act] at h
    exact congrArg Prod.snd (e.injective (Subtype.ext h))
  refine ⟨n, e, s, he, ?_⟩
  intro x
  rw [← inv]
  exact act x

theorem criticalSwap : CriticalSwapStatement.{u} := by
  intro W _ _ L a D h
  obtain ⟨n, e, θ, he, hs⟩ := h
  let f := L.dual.subtype.comp e.toMonoidHom
  have hf : Continuous f := continuous_subtype_val.comp he
  have inj : Function.Injective f := fun _ _ h => e.injective (Subtype.ext h)
  change ∀ x, D.s * f x * D.s⁻¹ = f (θ.symm x.2, θ x.1) at hs
  -- Continuity of the graph follows directly from conjugation on the product.
  let d := fun x : ComplexGL n => f (x, θ x)
  have hd : Continuous d := by
    have hc : Continuous (fun x : ComplexGL n => f (x, 1)) :=
      hf.comp (continuous_id.prodMk continuous_const)
    have eq : d = fun x => f (x, 1) * (D.s * f (x, 1) * D.s⁻¹) := by
      funext x
      rw [hs, ← map_mul]
      simp only [d, map_one, Prod.mk_mul_mk, mul_one, one_mul]
    rw [eq]
    exact hc.mul ((continuous_const.mul hc).mul continuous_const)
  have mem (x : ComplexGL n) : d x ∈ D.dual := by
    let : ConnectedSpace (ComplexGL n) := Langlands.Stabilization.Coefficient.connectedSpace_GL
    have h1 : 1 ∈ Set.range d := ⟨1, by simp only [d, map_one, Prod.mk_one_one]⟩
    apply D.mem_dual_iff.mpr
    refine (isConnected_range hd).isPreconnected.subset_connectedComponentIn h1 ?_ ⟨x, rfl⟩
    rintro _ ⟨y, rfl⟩
    refine ⟨(e (y, θ y)).property, ?_⟩
    exact mul_inv_eq_iff_eq_mul.mp (by simp [d, hs])
  have graph (x : ComplexGL n × ComplexGL n) (hx : f x ∈ D.dual) : x.2 = θ x.1 := by
    have heq : f (θ.symm x.2, θ x.1) = f x := by
      rw [← hs, D.commute_s_of_mem_dual hx, mul_inv_cancel_right]
    exact (congrArg Prod.snd (inj heq)).symm
  have lift (x : ComplexGL L.n) (hx : x ∈ L.dual) : ∃ p, f p = x := by
    obtain ⟨p, hp⟩ := e.surjective ⟨x, hx⟩
    exact ⟨p, congrArg Subtype.val hp⟩
  constructor
  · intro z hz
    refine ⟨D.dual_le hz.1, Subgroup.mem_centralizer_iff.mpr ?_⟩
    intro x hx
    obtain ⟨p, rfl⟩ := lift x hx
    obtain ⟨q, rfl⟩ := lift z (D.dual_le hz.1)
    have comm (g : ComplexGL n) : (g, θ g) * q = q * (g, θ g) := by
      apply inj
      rw [map_mul, map_mul]
      exact Subgroup.mem_centralizer_iff.mp hz.2 _ (mem g)
    rw [← map_mul, ← map_mul]
    apply congrArg f
    have first := congrArg Prod.fst (comm p.1)
    refine Prod.ext first ?_
    simpa only [Prod.snd_mul, MulEquiv.apply_symm_apply] using
      congrArg Prod.snd (comm (θ.symm p.2))
  have kernel : D.aut ≤ D.outKernel := by
    intro x hx
    obtain ⟨p, rfl⟩ := lift x hx.1
    refine ⟨hx, d p.1, mem p.1, ?_⟩
    intro y hy
    obtain ⟨q, rfl⟩ := lift y (D.dual_le hy)
    have h₁ := EndoscopicDatum.conj_mem_dual hx hy
    have h₂ := EndoscopicDatum.conj_mem_dual (D.dual_le_aut (mem p.1)) hy
    dsimp only [d] at h₂ ⊢
    rw [← map_inv, ← map_mul, ← map_mul] at h₁ h₂
    rw [← map_inv, ← map_inv, ← map_mul, ← map_mul, ← map_mul, ← map_mul]
    exact congrArg f (Prod.ext rfl ((graph _ h₁).trans (graph _ h₂).symm))
  refine ⟨fun x y => ?_⟩
  induction x using QuotientGroup.induction_on with
  | _ x =>
    induction y using QuotientGroup.induction_on with
    | _ y => exact QuotientGroup.eq.mpr (kernel (x⁻¹ * y).property)

end Langlands.Endoscopy.Tempered
