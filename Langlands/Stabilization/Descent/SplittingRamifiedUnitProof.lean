import Langlands.Stabilization.Descent.SplittingRamifiedUnit
import Langlands.Endoscopy.Weighted.UnramifiedUnitLangProof

/-! # Integral lifting and cancellation at a ramified datum -/

namespace Langlands.Stabilization.Descent

open Langlands.Endoscopy Langlands.Endoscopy.Weighted

universe u v w z s t l

namespace RamifiedUnit

variable {Γ : Type u} [Group Γ] {U : Type v} [Group U] [MulDistribMulAction Γ U]
  {Q : Type w} [Group Q] [MulDistribMulAction Γ Q]

/-- The period condition descends along an equivariant injection. -/
private lemma pull_period {H : Type*} [Group H] [MulDistribMulAction Γ H]
    (i : H →* U) (hi : Function.Injective i) (ei : ∀ (τ : Γ) x, i (τ • x) = τ • i x)
    (σ : Γ) (a : H) (h : PeriodicDefect σ (i a)) : PeriodicDefect σ a := by
  obtain ⟨n, hn, he⟩ := h
  have hc : Function.Semiconj i (fun x => (σ • x) * a) (fun y => (σ • y) * i a) :=
    fun x => by rw [map_mul, ei]
  refine ⟨n, hn, hi ?_⟩
  rw [hc.iterate_right n 1, map_one, he]

/-- Correct an integral lift by a solution of the Lang equation in the kernel.
The same Galois element must work in the two models. -/
private lemma lift_fixed {H : Type*} [Group H] [MulDistribMulAction Γ H]
    (J : Subgroup U) (I : Subgroup H) (p : U →* Q) (i : H →* U)
    (hi : Function.Injective i) (ei : ∀ (τ : Γ) x, i (τ • x) = τ • i x)
    (ep : ∀ (τ : Γ) x, p (τ • x) = τ • p x)
    (ex : I.map i = J ⊓ p.ker) (σ : Γ)
    (orbit : ∀ x ∈ J, ∀ τ : Γ, τ • x ∈ J ∧ ∃ n : ℕ, τ • x = (σ ^ n) • x)
    (period : ∀ a ∈ J, PeriodicDefect σ a ↔ ∃ b ∈ J, (σ • b)⁻¹ * b = a)
    (lang : ∀ a ∈ I, PeriodicDefect σ a ↔ ∃ b ∈ I, (σ • b)⁻¹ * b = a)
    (x : fixedIntegralImage Γ J p) : ∃ y ∈ J, p y = x.val ∧ ∀ τ : Γ, τ • y = y := by
  obtain ⟨y, hy, ey⟩ := x.property.1
  have hJ : (σ • y)⁻¹ * y ∈ J := J.mul_mem (J.inv_mem (orbit y hy σ).1) hy
  have hk : (σ • y)⁻¹ * y ∈ I.map i := by
    rw [ex]
    refine ⟨hJ, MonoidHom.mem_ker.mpr ?_⟩
    rw [map_mul, map_inv, ep, ey, x.property.2 σ, inv_mul_cancel]
  obtain ⟨a, ha, ea⟩ := hk
  have hp : PeriodicDefect σ (i a) := by
    rw [ea]
    exact (period _ hJ).mpr ⟨y, hy, rfl⟩
  obtain ⟨b, hb, eb⟩ := (lang a ha).mp (pull_period i hi ei σ a hp)
  have ib : i b ∈ J ⊓ p.ker := ex ▸ (show i b ∈ I.map i from ⟨b, hb, rfl⟩)
  have hfix : σ • (y * (i b)⁻¹) = y * (i b)⁻¹ := by
    have e := (congrArg i eb).trans ea
    rw [map_mul, map_inv, ei] at e
    rw [smul_mul', smul_inv']
    apply mul_right_cancel (b := i b)
    rw [mul_assoc, e, mul_inv_cancel_left, inv_mul_cancel_right]
  have hmem := J.mul_mem hy (J.inv_mem ib.1)
  refine ⟨_, hmem, ?_, fun τ => ?_⟩
  · rw [map_mul, map_inv, MonoidHom.mem_ker.mp ib.2, inv_one, mul_one, ey]
  · obtain ⟨n, en⟩ := (orbit _ hmem τ).2
    rw [en]
    clear en
    induction n with
    | zero => rw [pow_zero, one_smul]
    | succ n ih => rw [pow_succ, mul_smul, hfix, ih]

private lemma conj_mem {G : Type*} [Group G] {X : Type*}
    (B : TwistedSpace G X) (K : Subgroup G) (c : X) (g : G)
    (hn : g ∈ Subgroup.normalizer K) (hd : g * (B.ad c g)⁻¹ ∈ K)
    {x : X} (hx : x ∈ B.chart c '' (K : Set G)) :
    B.conj g⁻¹ x ∈ B.chart c '' (K : Set G) := by
  obtain ⟨k, hk, rfl⟩ := hx
  have hm := K.mul_mem ((Subgroup.mem_normalizer_iff.mp hn k).mp hk) hd
  refine ⟨_, hm, ((B.conj_chart_eq_iff c _ _ _).mpr ?_).symm⟩
  rw [inv_inv, map_inv, mul_assoc (g * k) g⁻¹, inv_mul_cancel_left]

private lemma cancel (J : Subgroup U) (p : U →* Q)
    (lift : ∀ x : fixedIntegralImage Γ J p, ∃ y ∈ J, p y = x.val ∧ ∀ τ : Γ, τ • y = y) :
    RamifiedUnitCancellation.{u, v, w, z, s, t, l} (Γ := Γ) J p := by
  intro T _ _ q hq eq θ hθ hz G _ X B K j e he hK hn a c C D
  have preserve (y : T) (hy : ∀ σ : Γ, σ • q y = q y) (x : X) (hx : x ∈ C) :
      B.conj (j y)⁻¹ x ∈ C := by
    apply conj_mem B K c (j y) (hn y hy) _ hx
    have had : B.ad c (j y) = j (θ y) := by
      unfold c
      rw [B.ad_left]
      change j a * B.ad e (j y) * (j a)⁻¹ = j (θ y)
      rw [he, ← map_mul, mul_comm a, map_mul, mul_inv_cancel_right]
    rw [had, ← map_inv, ← map_mul]
    apply hK
    intro σ
    have hker : (σ • y) * y⁻¹ ∈ q.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, eq, hy, mul_inv_cancel]
    have h := hz _ hker
    rw [map_mul, map_inv, hθ] at h
    rw [smul_mul', smul_inv', ← mul_inv_eq_one]
    calc
      _ = (σ • y * y⁻¹) * (σ • θ y * (θ y)⁻¹)⁻¹ := by
        simp only [mul_inv_rev, inv_inv]
        rw [mul_assoc, mul_assoc (σ • y) y⁻¹, mul_comm (θ y) y⁻¹,
          mul_left_comm (σ • θ y)⁻¹, mul_comm (σ • θ y)⁻¹]
      _ = 1 := by rw [h, mul_inv_cancel]
  have stable (y : T) (hy : ∀ σ : Γ, σ • q y = q y) : B.conj (j y)⁻¹ '' C = C := by
    refine Set.Subset.antisymm (Set.image_subset_iff.mpr (preserve y hy)) ?_
    intro x hx
    have hy' : ∀ σ : Γ, σ • q y⁻¹ = q y⁻¹ := by
      intro σ
      rw [map_inv, smul_inv', hy]
    refine ⟨_, preserve y⁻¹ hy' x hx, ?_⟩
    rw [← B.conj_mul, map_inv, inv_inv, mul_inv_cancel]
    simp only [TwistedSpace.conj, inv_one, B.one_left, B.right_one]
  refine ⟨stable, ?_⟩
  intro E _ _ π χ d r hχ eig transport
  by_contra h
  apply hχ
  refine MonoidHom.ext fun x => Units.ext ?_
  obtain ⟨u, hu, pu, fu⟩ := lift x
  rw [← hq] at hu
  obtain ⟨y, rfl⟩ := hu
  have tr := transport x y fu pu
  rw [stable y fu] at tr
  have hval := congrArg (r C) (eig x)
  rw [map_smul, smul_eq_mul, tr] at hval
  exact mul_right_cancel₀ h (hval.trans (one_mul _).symm)

end RamifiedUnit

open scoped CategoryTheory.MonObj

/-- The two integral Lang equations supply the lift needed for cancellation. -/
theorem splittingRamifiedUnit : SplittingRamifiedUnitStatement.{u, v, z, s, t, l} := by
  intro F _ _ _ _ _ G H hG hH M N hM hN Γ A Q _ _ p i hi ei ep ex
  obtain ⟨σ, lang⟩ := unramifiedUnitLang F
  obtain ⟨_, orbit, period⟩ := lang G hG M hM
  have lift := RamifiedUnit.lift_fixed (unramifiedUnit M) (unramifiedUnit N) p i hi ei ep ex σ
    (fun x hx => (orbit x hx).2) period (lang H hH N hN).2.2
  exact ⟨lift, RamifiedUnit.cancel _ _ lift⟩

end Langlands.Stabilization.Descent
