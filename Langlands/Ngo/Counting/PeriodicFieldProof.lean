import Langlands.Ngo.Counting.PeriodicField
import Mathlib.LinearAlgebra.Basis.VectorSpace
import Mathlib.LinearAlgebra.LinearIndependent.Basic

/-! # Periodic scalar descent by independence of field embeddings -/

namespace Langlands.Ngo.Counting

open IntermediateField Function

universe u v w

section Trace

variable {F : Type u} {E : Type w} [Field F] [Field E] [Algebra F E]

private lemma fixed_sum_powers (σ : Gal(E/F)) (n : ℕ) (y : E) (hy : (σ ^ n) y = y) :
    σ (∑ i : Fin n, (σ ^ i.val) y) = ∑ i : Fin n, (σ ^ i.val) y := by
  let f (k : ℕ) := (σ ^ k) y
  have hs (k : ℕ) : σ (f k) = f (k+1) := by
    rw [show f (k+1) = (σ ^ (k+1)) y from rfl, pow_succ']
    rfl
  rw [Fin.sum_univ_eq_sum_range f n, map_sum]
  simp_rw [hs]
  have h := (Finset.sum_range_succ' f n).symm.trans (Finset.sum_range_succ f n)
  rw [show f n = f 0 from hy.trans (by simp [f])] at h
  exact add_right_cancel h

-- The trace of x times each test scalar lies in the small field. Projecting
-- off this field leaves a linear relation on the conjugate embeddings.
private lemma descends_by_trace {U D : Type v} [Field U] [Algebra F U] [Field D]
    (j : U →ₐ[F] E) (σ : Gal(E/F)) (hfix : ∀ y, σ y = y → ∃ a, j a = y)
    (n : ℕ) (hn : 0 < n) (b : D →* E) (hb : ∀ d, (σ ^ n) (b d) = b d)
    (ζ : Fin n → D →* E) (hz : ∀ i d, ζ i d = (σ ^ i.val) (b d))
    (hzU : ∀ i d, ∃ a, j a = ζ i d) (hinj : Injective ζ)
    (x : E) (hx : (σ ^ n) x = x) : ∃ a, j a = x := by
  let : Algebra U E := j.toRingHom.toAlgebra
  let f := Algebra.linearMap U E
  obtain ⟨r, hr⟩ := f.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr j.injective)
  let ψ : E →ₗ[U] E := LinearMap.id - f.comp r
  have hψ (a : U) : ψ (j a) = 0 := by
    have ha : r (f a) = a := DFunLike.congr_fun hr a
    change f a - f (r (f a)) = 0
    rw [ha, sub_self]
  have hmul (i : Fin n) (d : D) :
      ψ ((σ ^ i.val) x) * ζ i d = ψ ((σ ^ i.val) (x * b d)) := by
    rw [map_mul, ← hz, mul_comm, mul_comm ((σ ^ i.val) x)]
    obtain ⟨a, ha⟩ := hzU i d
    rw [← ha]
    have h := ψ.map_smul a ((σ ^ i.val) x)
    rw [Algebra.smul_def, Algebra.smul_def] at h
    exact h.symm
  have hli := (linearIndependent_monoidHom D E).comp ζ hinj
  have hzero : ∀ i : Fin n, ψ ((σ ^ i.val) x) = 0 := by
    apply (Fintype.linearIndependent_iff.mp hli) (fun i => ψ ((σ ^ i.val) x))
    funext d
    rw [Finset.sum_apply]
    change ∑ i, ψ ((σ ^ i.val) x) * ζ i d = 0
    simp_rw [hmul]
    rw [← map_sum]
    obtain ⟨a, ha⟩ := hfix _ (fixed_sum_powers σ n (x * b d) (by rw [map_mul, hx, hb]))
    rw [← ha, hψ]
  have hx' : ψ x = 0 := by simpa using hzero ⟨0, hn⟩
  exact ⟨r x, (sub_eq_zero.mp (show x - f (r x) = 0 from hx')).symm⟩

end Trace

private lemma powers_separate {F : Type u} {K : Type v} [Field F] [Field K]
    [Algebra F K] [IsGalois F K] (Fr : Gal(K/F)) (n : ℕ) (hn : 0 < n)
    (v : Gal(K/F) →* Multiplicative (ZMod n)) (hv : IsLocallyConstant v)
    (hvF : v Fr = Multiplicative.ofAdd 1) (i k : Fin n)
    (h : ∀ d : fixedField v.ker, (Fr ^ i.val) d.val = (Fr ^ k.val) d.val) :
    i = k := by
  have : NeZero n := ⟨hn.ne'⟩
  have hk : (fixedField v.ker).fixingSubgroup = v.ker :=
    InfiniteGalois.fixingSubgroup_fixedField ⟨v.ker, hv.isClosed_fiber 1⟩
  have hm : (Fr ^ k.val)⁻¹ * Fr ^ i.val ∈ v.ker := by
    rw [← hk, IntermediateField.mem_fixingSubgroup_iff]
    intro d hd
    change (Fr ^ k.val).symm ((Fr ^ i.val) d) = d
    rw [show (Fr ^ i.val) d = (Fr ^ k.val) d from h ⟨d, hd⟩]
    exact AlgEquiv.symm_apply_apply _ _
  rw [MonoidHom.mem_ker, map_mul, map_inv, inv_mul_eq_one] at hm
  have hvp (m : ℕ) : (v (Fr ^ m)).toAdd = (m : ZMod n) := by
    rw [map_pow, hvF]
    change m • (1 : ZMod n) = _
    simp
  have he : (i.val : ZMod n) = (k.val : ZMod n) := by
    rw [← hvp, ← hvp, hm]
  have he' := congrArg ZMod.val he
  rw [ZMod.val_natCast, ZMod.val_natCast,
    Nat.mod_eq_of_lt i.isLt, Nat.mod_eq_of_lt k.isLt] at he'
  exact Fin.ext he'

/-- Descent for one Frobenius implies descent for every positive power. -/
theorem periodicField : PeriodicFieldStatement.{u,v,w} := by
  intro F K _ _ _ _ I _ Fr hFr U E _ _ j σ hj hfix n hn x
  have hjp (m : ℕ) (a : U) : j ((Fr.restrictNormal U ^ m) a) = (σ ^ m) (j a) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', pow_succ' σ]
      exact (hj _).trans (congrArg σ ih)
  have hval (m : ℕ) (a : U) : ((Fr.restrictNormal U ^ m) a).val = (Fr ^ m) a.val := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [pow_succ', pow_succ' Fr]
      exact (Fr.restrictNormal_commutes U _).trans (congrArg Fr ih)
  change σ^[n] x = x ↔ _
  rw [← AlgEquiv.coe_pow]
  constructor
  · intro hx
    suffices ∃ a : U, j a = x by
      obtain ⟨a, rfl⟩ := this
      refine ⟨a, rfl, ?_⟩
      have ha := j.injective ((hjp n a).trans hx)
      rw [← hval, ha]
    obtain ⟨v, hv, hvF, hvI⟩ := hFr.2 n hn
    let D := fixedField v.ker
    have hD : D ≤ U := fixedField_le (fun i hi => hvI ⟨i, hi⟩)
    let b := IntermediateField.inclusion hD
    have hnFr : Fr ^ n ∈ v.ker := by
      rw [MonoidHom.mem_ker, map_pow, hvF]
      apply Multiplicative.toAdd.injective
      change n • (1 : ZMod n) = 0
      simp
    have hb (d : D) : (σ ^ n) (j (b d)) = j (b d) := by
      rw [← hjp]
      apply congrArg j
      apply Subtype.ext
      rw [hval]
      exact (mem_fixedField_iff v.ker d.val).mp d.property _ hnFr
    let B := (j.comp b).toMonoidHom
    let ζ (i : Fin n) : D →* E := (σ ^ i.val).toAlgHom.toMonoidHom.comp B
    have hz (i : Fin n) (d : D) : ζ i d = (σ ^ i.val) (j (b d)) := rfl
    refine descends_by_trace j σ hfix n hn B hb ζ hz
      (fun i d => ⟨_, hjp i.val (b d)⟩) ?_ x hx
    intro i k h
    apply powers_separate Fr n hn v hv hvF i k
    intro d
    have he : (σ ^ i.val) (j (b d)) = (σ ^ k.val) (j (b d)) := DFunLike.congr_fun h d
    rw [← hjp, ← hjp] at he
    have he' := congrArg (fun a : U => a.val) (j.injective he)
    rw [hval, hval] at he'
    exact he'
  · rintro ⟨a, rfl, ha⟩
    have he : (Fr.restrictNormal U ^ n) a = a := Subtype.ext ((hval n a).trans ha)
    rw [← hjp, he]

end Langlands.Ngo.Counting
