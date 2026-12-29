import Langlands.Ngo.Hitchin.TameNormLoop
import Langlands.Ngo.Local.TameTorusQuotientProof
import Langlands.Ngo.Local.TameOrbitProduct
import Langlands.Ngo.Hitchin.DiscParameterProof

/-! # Computing loop classes by the tame evaluation of a norm -/

noncomputable section
universe u w t r v l z
open CategoryTheory AlgebraicGeometry Multiplicative Representation
open Langlands.GroupScheme Langlands.GroupScheme.Loop Langlands.LocalField.TameLaurent

namespace Langlands.Ngo.Hitchin
open Local

set_option autoImplicit false
set_option maxHeartbeats 1600000

private theorem quotient_neutral {k : Type u} [Field k] {L : Type r} [Field L]
    [Algebra (LaurentSeries k) L] [Algebra (PowerSeries k) L]
    [IsScalarTower (PowerSeries k) (LaurentSeries k) L] [FiniteDimensional (LaurentSeries k) L]
    {c : Coordinates k L} {ζ : kˣ} {M : Type l} [AddCommGroup M] [Module.Free ℤ M]
    {s : Module.End ℤ M} (hs : s ^ Module.finrank (LaurentSeries k) L = 1)
    {p q : Multiplicative M →* Lˣ} {y : M →ₗ[ℤ] ℤ}
    (hp : tameRepresents c ζ s p y) (hq : tameRepresents c ζ s q y) :
    tameNeutral c s (q⁻¹ * p) := by
  apply (tameRepresents_zero_iff c ζ hs _).mp
  constructor
  · intro x
    rw [MonoidHom.mul_apply, MonoidHom.inv_apply, map_mul, map_inv, toAdd_mul, toAdd_inv,
      hq.1 x, hp.1 x, neg_add_cancel, LinearMap.zero_apply]
  · intro x hx
    rw [MonoidHom.mul_apply, MonoidHom.inv_apply, map_mul, map_inv, hq.2 x hx, hp.2 x hx,
      inv_mul_cancel, LinearMap.zero_apply, zpow_zero]

/-- Equal tame classes differ by an integral correction in the common model. -/
theorem tameNormLoop : TameNormLoopStatement.{u,w,t,r,v,l,z} := by
  intro k _ _ X Z _ _ _ _ _ _ _ p _ _ _ K D v d y hy hp J _ _ E u hu
    I _ N _ B G H _ _ _ _ _ _ U b i j q f hj hf
    L _ _ _ _ _ c ζ σ hσ W _ _ h a hn ha h1 ho M _ _ s e α hs he
    ev hev hint A _ ρ val hv x P hP n hx
  let z := d.changeGroup (U.column b n ≫ q) u
  have hz : tameRepresents c ζ s (ev z) (e n) := by
    have hB (g : W) (t : M) : e (α (h * g) n) (s t) = e (α g n) t := by
      rw [map_mul, Module.End.mul_apply, he]
    simpa only [map_one, Module.End.one_apply] using
      tameRepresents_deckNorm (B := fun g => e (α g n)) hσ ha hB hn h1 ho (ev z) (hev n)
  have ht : tameNeutral c s (ev (z⁻¹ * d.changeGroup j x)) := by
    rw [map_mul, map_inv]
    exact quotient_neutral hs (hv x n hx.symm) hz
  obtain ⟨t, ht⟩ := hint _ ht
  apply hj
  rw [hf]
  exact ((discParameter X Z p D v d y hy hp J E).2 u hu U b j q x P hP n t
    (inv_mul_eq_iff_eq_mul.mp ht)).symm

end Langlands.Ngo.Hitchin
