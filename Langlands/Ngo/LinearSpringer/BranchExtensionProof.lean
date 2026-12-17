import Langlands.Ngo.LinearSpringer.BranchExtension
import Mathlib.RingTheory.Flat.Basic
import Mathlib.RingTheory.TensorProduct.Quotient
import Mathlib.RingTheory.IntegralClosure.GoingDown
import Mathlib.RingTheory.PowerSeries.WeierstrassPreparation

/-! # Descent of Laurent units modulo integral units -/

open scoped TensorProduct
open Algebra.TensorProduct

universe u

namespace Langlands.Ngo.LinearSpringer
namespace BranchExtension

variable {B S E F : Type u} [CommRing B] [CommRing S] [CommRing E] [CommRing F]

/-- Pull a divisor of an original element back up to a unit. Induct on its principal
ideal, which strictly increases when we remove a maximal ideal generator. -/
private lemma pullDivisor [IsNoetherianRing B] (g : B →+* S) (h : B →+* E)
    (hh : Function.Injective h)
    (hcancel : ∀ p : B, IsUnit (h p) → ∀ a b, g p * a = g p * b → a = b)
    (hmax : ∀ M : Ideal B, M.IsMaximal → ∃ p : B, M = Ideal.span {p})
    (hprime : ∀ p : B, (Ideal.span {p}).IsMaximal →
      ∀ a b : S, g p ∣ a * b → g p ∣ a ∨ g p ∣ b)
    (t : B) (ht : IsUnit (h t)) (a b : S) (hab : a * b = g t) :
    ∃ d : B, IsUnit (h d) ∧ ∃ u : Sˣ, a = g d * u.val := by
  generalize hid : Ideal.span {t} = I
  induction I using WellFoundedGT.induction generalizing t a b with
  | ind I ih =>
    subst I
    by_cases hu : IsUnit t
    · have ha : IsUnit a := isUnit_of_mul_isUnit_left (hab.symm ▸ hu.map g)
      exact ⟨1, by simp, ha.unit, by simp⟩
    obtain ⟨M, hm, hle⟩ := Ideal.exists_le_maximal (Ideal.span {t})
      (mt Ideal.span_singleton_eq_top.mp hu)
    obtain ⟨p, rfl⟩ := hmax M hm
    obtain ⟨r, rfl⟩ := Ideal.span_singleton_le_span_singleton.mp hle
    rw [map_mul] at ht hab
    have hp := isUnit_of_mul_isUnit_left ht
    have hr := isUnit_of_mul_isUnit_right ht
    have hlt : Ideal.span {p * r} < Ideal.span {r} := by
      refine lt_of_le_not_ge (Ideal.span_singleton_le_span_singleton.mpr (dvd_mul_left _ _)) ?_
      intro hle'
      obtain ⟨w, hw⟩ := Ideal.span_singleton_le_span_singleton.mp hle'
      apply hm.ne_top
      apply Ideal.span_singleton_eq_top.mpr
      apply IsUnit.of_mul_eq_one w
      apply hh
      apply hr.mul_left_cancel
      rw [← map_mul, ← map_mul, mul_one, mul_left_comm, ← mul_assoc, ← hw]
    rcases hprime p hm a b (by rw [hab]; exact dvd_mul_right _ _) with ha | hb
    · obtain ⟨v, rfl⟩ := ha
      have hv : v * b = g r := hcancel p hp _ _ (by rwa [← mul_assoc])
      obtain ⟨d, hd, u, hu'⟩ := ih _ hlt r hr v b hv rfl
      exact ⟨p * d, by rw [map_mul]; exact hp.mul hd, u, by rw [hu', map_mul, mul_assoc]⟩
    · obtain ⟨v, rfl⟩ := hb
      have hv : a * v = g r := hcancel p hp _ _ (by rwa [mul_left_comm])
      exact ih _ hlt r hr a v hv rfl

variable {k L : Type u} [Field k] [IsAlgClosed k] [Field L] [Algebra k L]

private lemma constant_image {A : Type u} [CommRing A] (j : PowerSeries L →+* A)
    (hj : j PowerSeries.X = 0) (x : PowerSeries L) :
    j (PowerSeries.C (PowerSeries.constantCoeff x)) = j x := by
  symm
  rw [← sub_eq_zero, ← map_sub, PowerSeries.sub_const_eq_X_mul_shift, map_mul, hj, zero_mul]

variable [Algebra (PowerSeries k) B] [Module.Finite (PowerSeries k) B]

private lemma residue (M : Ideal B) [M.IsMaximal] :
    Function.Surjective (algebraMap (PowerSeries k) (B ⧸ M)) ∧
      algebraMap (PowerSeries k) (B ⧸ M) PowerSeries.X = 0 := by
  let j := algebraMap (PowerSeries k) (B ⧸ M)
  have hX : j PowerSeries.X = 0 := by
    change Ideal.Quotient.mk M (algebraMap (PowerSeries k) B PowerSeries.X) = 0
    rw [Ideal.Quotient.eq_zero_iff_mem]
    change PowerSeries.X ∈ M.under (PowerSeries k)
    rw [IsLocalRing.eq_maximalIdeal (Ideal.IsMaximal.under (PowerSeries k) M),
      PowerSeries.maximalIdeal_eq_span_X]
    exact Ideal.subset_span (Set.mem_singleton _)
  have hfin : (j.comp PowerSeries.C).Finite := by
    apply RingHom.Finite.of_comp_finite (f := PowerSeries.constantCoeff)
    have hid : (j.comp PowerSeries.C).comp PowerSeries.constantCoeff = j := by
      ext x
      exact constant_image j hX x
    rw [hid]
    exact RingHom.finite_algebraMap.mpr inferInstance
  refine ⟨?_, hX⟩
  intro y
  obtain ⟨c, hc⟩ := (IsAlgClosed.ringHom_bijective_of_isIntegral _ hfin.to_isIntegral).2 y
  exact ⟨PowerSeries.C c, hc⟩

private lemma baseDivides (p : B) (hm : (Ideal.span {p}).IsMaximal)
    (a b : B ⊗[PowerSeries k] PowerSeries L)
    (hab : algebraMap B (B ⊗[PowerSeries k] PowerSeries L) p ∣ a * b) :
    algebraMap B (B ⊗[PowerSeries k] PowerSeries L) p ∣ a ∨
      algebraMap B (B ⊗[PowerSeries k] PowerSeries L) p ∣ b := by
  let M : Ideal B := Ideal.span {p}
  let T := B ⊗[PowerSeries k] PowerSeries L
  let A := (B ⧸ M) ⊗[PowerSeries k] PowerSeries L
  let j : PowerSeries L →ₐ[PowerSeries k] A := includeRight
  obtain ⟨hs, hX⟩ := residue (k := k) M
  have hsur : Function.Surjective j := includeRight_surjective _ hs
  have hj : j PowerSeries.X = 0 := by
    have hmap : algebraMap (PowerSeries k) (PowerSeries L) PowerSeries.X =
        PowerSeries.X := PowerSeries.map_X _
    rw [← hmap, AlgHom.commutes]
    change algebraMap (PowerSeries k) ((B ⧸ M) ⊗[PowerSeries k] PowerSeries L) _ = 0
    rw [Algebra.TensorProduct.algebraMap_apply, hX, TensorProduct.zero_tmul]
  have hd : ∀ x y : A, x * y = 0 → x = 0 ∨ y = 0 := by
    intro x y hxy
    obtain ⟨z, rfl⟩ := hsur x
    have hz' : j (PowerSeries.C (PowerSeries.constantCoeff z)) = j z :=
      constant_image j.toRingHom hj z
    rw [← hz'] at hxy ⊢
    by_cases hz : PowerSeries.constantCoeff z = 0
    · left; rw [hz, map_zero, map_zero]
    · right
      exact ((isUnit_iff_ne_zero.mpr hz).map PowerSeries.C |>.map j.toRingHom).mul_left_cancel
        (hxy.trans (mul_zero _).symm)
  let e := quotientTensorEquiv (R := PowerSeries k) (PowerSeries k) (PowerSeries L) B M
  let q := e.symm.toRingEquiv.toRingHom.comp (Ideal.Quotient.mk (M.map (algebraMap B T)))
  have hq (x : T) : q x = 0 ↔ algebraMap B T p ∣ x := by
    change e.symm (Ideal.Quotient.mk _ x) = 0 ↔ _
    rw [map_eq_zero_iff e.symm e.symm.injective, Ideal.Quotient.eq_zero_iff_mem]
    dsimp only [M]
    rw [Ideal.map_span, Set.image_singleton, Ideal.mem_span_singleton]
  exact (hd (q a) (q b) (by rw [← map_mul]; exact (hq _).mpr hab)).imp (hq a).mp (hq b).mp

private lemma decompose [IsNoetherianRing B]
    (g : B →+* S) (h : B →+* E) (j : S →+* F) (f : E →+* F)
    (hh : Function.Injective h) (hj : Function.Injective j)
    (he : ∀ a, j (g a) = f (h a))
    (hmax : ∀ M : Ideal B, M.IsMaximal → ∃ p : B, M = Ideal.span {p})
    (hprime : ∀ p : B, (Ideal.span {p}).IsMaximal →
      ∀ a b : S, g p ∣ a * b → g p ∣ a ∨ g p ∣ b)
    (t : B) (ht : IsUnit (h t))
    (hclear : ∀ x : F, ∃ n : ℕ, ∃ a : S, x * f (h t) ^ n = j a)
    (x : Fˣ) : ∃ (y : Eˣ) (z : Sˣ), x.val = f y.val * j z.val := by
  have hc : ∀ p : B, IsUnit (h p) → ∀ a b, g p * a = g p * b → a = b := by
    intro p hp a b hab
    apply hj
    apply (hp.map f).mul_left_cancel
    rw [← he, ← map_mul, ← map_mul, hab]
  obtain ⟨n, a, ha⟩ := hclear x.val
  obtain ⟨m, b, hb⟩ := hclear (x⁻¹).val
  have hab : a * b = g (t ^ (n + m)) := by
    apply hj
    rw [map_mul, ← ha, ← hb, he, map_pow, map_pow, pow_add, mul_mul_mul_comm,
      Units.mul_inv, one_mul]
  obtain ⟨d, hd, u, rfl⟩ := pullDivisor g h hh hc hmax hprime _ (by rw [map_pow]; exact ht.pow _) a b hab
  refine ⟨hd.unit * (ht.unit ^ n)⁻¹, u, ?_⟩
  apply ((ht.map f).pow n).mul_right_cancel
  rw [ha, map_mul, he, mul_right_comm, ← map_pow, ← map_mul]
  change f (h d) * j u.val = f (↑(hd.unit * (ht.unit ^ n)⁻¹ * ht.unit ^ n)) * j u.val
  rw [mul_assoc, inv_mul_cancel, mul_one, IsUnit.unit_spec]

omit [IsAlgClosed k] [Module.Finite (PowerSeries k) B] in
private lemma clearTensor (ι : PowerSeries L →ₐ[PowerSeries k] LaurentSeries L)
    (hι : ∀ z, ι z = algebraMap (PowerSeries L) (LaurentSeries L) z)
    (x : B ⊗[PowerSeries k] LaurentSeries L) :
    ∃ n : ℕ, ∃ a : B ⊗[PowerSeries k] PowerSeries L,
      x * (1 ⊗ₜ[PowerSeries k] (ι PowerSeries.X)) ^ n =
        Algebra.TensorProduct.map (AlgHom.id (PowerSeries k) B) ι a := by
  induction x using TensorProduct.inductionOn with
  | tmul b z =>
    obtain ⟨n, a, ha⟩ := IsLocalization.Away.surj (PowerSeries.X : PowerSeries L) z
    refine ⟨n, b ⊗ₜ[PowerSeries k] a, ?_⟩
    rw [tmul_pow, one_pow, tmul_mul_tmul, mul_one, map_tmul, hι, hι, ha]
    rfl
  | add x y hx hy =>
    obtain ⟨n, a, ha⟩ := hx
    obtain ⟨m, b, hb⟩ := hy
    let t : B ⊗[PowerSeries k] PowerSeries L :=
      1 ⊗ₜ[PowerSeries k] (PowerSeries.X : PowerSeries L)
    refine ⟨n + m, a * t ^ m + b * t ^ n, ?_⟩
    rw [add_mul, pow_add, ← mul_assoc, ha, mul_comm (_ ^ n) (_ ^ m),
      ← mul_assoc y, hb, map_add, map_mul, map_mul, map_pow, map_pow]
    simp only [t, map_tmul, map_one]

end BranchExtension

open BranchExtension

/-- The quotient by integral units acquires no new classes over an extension
of the algebraically closed coefficient field. -/
theorem branchExtension : BranchExtensionStatement.{u} := by
  intro k _ _ B _ _ _ _ hmax L _ _
  let O := PowerSeries k
  let S := B ⊗[O] PowerSeries L
  let E := B ⊗[O] LaurentSeries k
  let F := B ⊗[O] LaurentSeries L
  let ι : PowerSeries L →ₐ[O] LaurentSeries L :=
    { __ := algebraMap (PowerSeries L) (LaurentSeries L)
      commutes' := fun _ => rfl }
  let X : O := PowerSeries.X
  have hX : algebraMap O (PowerSeries L) X = PowerSeries.X := PowerSeries.map_X _
  have hu : IsUnit (algebraMap O (LaurentSeries L) X) := by
    rw [← ι.commutes, hX]
    exact IsLocalization.Away.algebraMap_isUnit (PowerSeries.X : PowerSeries L)
      (S := LaurentSeries L)
  refine ⟨⟨{ __ := IsLocalization.Away.lift X hu
             commutes' := IsLocalization.Away.lift_eq X hu }⟩, ?_⟩
  intro f x
  let j : S →ₐ[O] F := Algebra.TensorProduct.map (AlgHom.id O B) ι
  let φ : E →ₐ[O] F := Algebra.TensorProduct.map (AlgHom.id O B) f
  let t := algebraMap O B X
  have hh : Function.Injective (algebraMap B E) := by
    exact includeLeft_injective (R := O) (S := O) (A := B) (B := LaurentSeries k)
      (IsFractionRing.injective (PowerSeries k) (LaurentSeries k))
  have hj : Function.Injective j := by
    have hi : Function.Injective ι.toLinearMap :=
      IsFractionRing.injective (PowerSeries L) (LaurentSeries L)
    exact Module.Flat.lTensor_preserves_injective_linearMap (M := B) ι.toLinearMap hi
  have he (a : B) : j (algebraMap B S a) = φ (algebraMap B E a) := by
    change j (a ⊗ₜ[O] 1) = φ (a ⊗ₜ[O] 1)
    dsimp only [j, φ, O]
    rw [map_tmul, map_tmul, map_one, map_one]
  have ht : algebraMap B E t = 1 ⊗ₜ[O] (algebraMap O (LaurentSeries k) X) := by
    exact (includeRight (R := O) (A := B) (B := LaurentSeries k)).commutes X |>.symm
  have hut : IsUnit (algebraMap B E t) := by
    rw [ht]
    exact (IsLocalization.Away.algebraMap_isUnit X (S := LaurentSeries k)).map
      (includeRight (R := O) (A := B) (B := LaurentSeries k))
  have hclear (z : F) : ∃ n : ℕ, ∃ a : S, z * φ (algebraMap B E t) ^ n = j a := by
    rw [ht]
    dsimp only [φ, O]
    rw [map_tmul, map_one, f.commutes, ← ι.commutes X, hX]
    exact clearTensor ι (fun _ => rfl) z
  let _ : IsNoetherianRing B := IsNoetherianRing.of_finite (PowerSeries k) B
  exact decompose (algebraMap B S) (algebraMap B E) j.toRingHom φ.toRingHom
    hh hj he hmax (baseDivides (k := k) (L := L)) t hut hclear x

end Langlands.Ngo.LinearSpringer
