import Langlands.Stabilization.Global.HeckeWhittaker

/-! # Proof of the global Whittaker multiplier and the twisted product formula -/

noncomputable section
set_option autoImplicit false
open Langlands.Global
open Langlands.Endoscopy.TransferFactor Langlands.Endoscopy.TransferFactor.Global
open Langlands.Endoscopy.TwistedTransferFactor

namespace Langlands.Stabilization.Global

universe u w

namespace HeckeWhittaker

section FiniteProducts
variable {ι : Type*} {f g : ι → ℂˣ} {a b : ℂˣ}

private theorem mul_prod (hf : HasFiniteProduct f a) (hg : HasFiniteProduct g b) :
    HasFiniteProduct (fun i => f i * g i) (a * b) :=
  ⟨hf.1.mul hg.1, (finprod_mul_distrib hf.1 hg.1).trans (congrArg₂ (· * ·) hf.2 hg.2)⟩

private theorem div_prod (hf : HasFiniteProduct f a) (hg : HasFiniteProduct g b) :
    HasFiniteProduct (fun i => f i / g i) (a / b) :=
  ⟨hf.1.div hg.1, (finprod_div_distrib hf.1 hg.1).trans (congrArg₂ (· / ·) hf.2 hg.2)⟩

private theorem inv_prod (hf : HasFiniteProduct f a) :
    HasFiniteProduct (fun i => (f i)⁻¹) a⁻¹ :=
  ⟨hf.1.fun_inv, (finprod_inv_distrib f).trans (congrArg Inv.inv hf.2)⟩

end FiniteProducts

variable {F : Type} [Field F] [NumberField F]

/-- The quotient of the root numbers of the two lattices has finite product one. -/
theorem Data.epsilon_product (d : Data F) {ε : TorusRootNumbers F} (hε : HasArtinProduct ε) :
    HasFiniteProduct (d.epsilon ε) 1 := by
  have h := div_prod (hε d.fixed d.pos d.ψ d.rational) (hε d.target d.neg d.ψ d.rational)
  rw [div_one] at h
  exact h

variable {X : Type u} {L : Twisted.Family.{u,w} F X} {W : Type} [Group W]
  {a : Twisted.Reference L W} {n : Convention} {Δ : Places F → X → ℂˣ}

/-- The localized third terms have product the obstruction pairing at the reference. -/
theorem Splitting.third_product (S : Splitting L a n Δ) :
    HasFiniteProduct S.third a.obs.value := by
  have hp := S.compatible S.lift.z a.obs.k S.lift.hz a.obs.hk
  rw [S.lift.projects, ← funext S.lift.components] at hp
  exact hp

/-- Given the product formulas for the first, second and discriminant terms at the
reference, the splitting-normalized family has product the reference weight there. -/
theorem Splitting.base_product (S : Splitting L a n Δ)
    (hI : HasFiniteProduct (fun v => (L.values v).I a.x) 1)
    (hII : HasFiniteProduct (fun v => (L.values v).II a.x) 1)
    (hIV : HasFiniteProduct (fun v => (L.values v).IV a.x) 1) :
    HasFiniteProduct (fun v => Δ v a.x) (a.weight L n) := by
  have hc := S.third_product
  have e : (fun v => Δ v a.x) = fun v => baseValue L a n S.third v := funext S.base
  rw [e]
  cases n with
  | prime =>
    have h := mul_prod (mul_prod (inv_prod (mul_prod hI hc)) hII) hIV
    refine ⟨h.1, h.2.trans ?_⟩
    simp [Twisted.Reference.weight]
  | renormalized =>
    have h := mul_prod (mul_prod (mul_prod hI (inv_prod hII)) hc) hIV
    refine ⟨h.1, h.2.trans ?_⟩
    simp [Twisted.Reference.weight]

/-- An absolute family whose values at the reference have product the reference
weight has product the adelic factor at every match with finitely supported
relative terms. -/
theorem absolute_product (hΔ : L.Absolute n Δ)
    (ha : HasFiniteProduct (fun v => Δ v a.x) (a.weight L n))
    (x : X) (hx : (L.ratio n x a.x).HasFiniteMulSupport) :
    HasFiniteProduct (fun v => Δ v x) (Twisted.deltaA L n a x) := by
  have e : (fun v => Δ v x) = fun v => L.ratio n x a.x v * Δ v a.x := by
    funext v
    rw [← hΔ, div_mul_cancel]
  rw [e]
  exact mul_prod ⟨hx, rfl⟩ ha

end HeckeWhittaker

open HeckeWhittaker

/-- The virtual root number has finite product one, and multiplying a
splitting-normalized absolute family by it gives an absolute family with the
same products at the reference and at every match with finitely supported
relative terms. -/
theorem heckeWhittaker : HeckeWhittakerStatement.{u,w} := by
  intro P F _ _ d ε hε
  have he := d.epsilon_product hε
  refine ⟨he, ?_⟩
  intro W _ X L a b r ha hb hr n Δ S
  obtain ⟨hI, hII, hIV, -, -, hn⟩ := P L a b r ha hb hr
  obtain ⟨-, -, hΔ⟩ := hn n
  obtain ⟨hind, -, -⟩ := hΔ Δ S.absolute
  have hbase := S.base_product hI hII hIV
  intro Δψ
  refine ⟨?_, ?_, ?_⟩
  · intro v x y
    show d.epsilon ε v * Δ v x / (d.epsilon ε v * Δ v y) = L.ratio n x y v
    rw [mul_div_mul_left_eq_div]
    exact S.absolute v x y
  · have h := mul_prod he hbase
    exact ⟨h.1, h.2.trans (one_mul _)⟩
  · intro x hx
    have hx' := absolute_product S.absolute hbase x hx
    have h := mul_prod he hx'
    exact ⟨(hind x hx).2, hx', h.1, h.2.trans (one_mul _)⟩

end Langlands.Stabilization.Global
