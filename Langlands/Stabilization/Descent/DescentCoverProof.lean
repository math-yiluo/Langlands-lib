import Langlands.Stabilization.Descent.DescentCover

/-! # Evaluating the dual pullback average and cancelling the volume -/

namespace Langlands.Stabilization.Descent

open Global Filter DescentAssembly
open scoped Classical

private lemma cancel_cover_volume (m : DescentUniform.Volume) (n t b x : ℂ)
    (hn : n ≠ 0) (ht : m.τ ≠ 0) :
    n⁻¹ * t * (↑m.mass * (n * b * ((↑((m.τ * (ZLattice.covolume m.lattice m.μ)⁻¹)⁻¹) : ℂ) * x))) =
      t * (((m.G.index : ℂ)⁻¹ * b) * x) := by
  have hc : (↑(ZLattice.covolume m.lattice m.μ) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (ZLattice.covolume_ne_zero _ _)
  have hτ : (↑m.τ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ht
  unfold DescentUniform.Volume.mass
  push_cast
  field_simp

theorem descentCover : DescentCoverStatement := by
  intro hi he F _ _ P V _ R Y Z hsum ht hm
  filter_upwards [hsum, eventually_all.mpr hm] with W hW hZ
  have hinner (d : R) : (Nat.card (Y.U W d) : ℂ)⁻¹ * (∑ a, (Y.weight W d a : ℂ) * Y.X W d a) =
      (Nat.card Z.Weyl : ℂ) * (Y.ω (Y.b W d) : ℂ) * Z.average W d (Z.f d) := by
    simp only [Family.Cover.average, LinearMap.smul_apply, LinearMap.sum_apply, smul_eq_mul,
      Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro a _
    obtain ⟨⟨e⟩, ho, hs, L, hL⟩ := (hZ d).1 a
    have hX := ((he hi Y d (Z.sc W d a) L).2 ho W a (Z.pull W d a (Z.f d)) hL).2 hs
    rw [hX, Nat.card_congr e, Family.weight, map_mul, Units.val_mul]
    change _ = _ * (_ * (_ * (Z.sc W d a).invariant (Z.pull W d a (Z.f d))))
    ring
  refine ⟨hW.1, hinner, ?_⟩
  rw [hW.2, Family.rationalSum, Finset.mul_sum,
    Finset.mul_sum (a := (Nat.card (Z.chambers.fix Z.p) : ℂ)⁻¹)]
  apply Finset.sum_congr rfl
  intro d _
  have hz := (hZ d).2
  unfold Family.Cover.Comparison at hz
  rw [hinner, hz, LinearMap.smul_apply, smul_eq_mul]
  exact cancel_cover_volume (Y.m d) _ _ _ _ (by exact_mod_cast (Nat.card_pos (α := Z.Weyl)).ne') (ht d)

end Langlands.Stabilization.Descent
