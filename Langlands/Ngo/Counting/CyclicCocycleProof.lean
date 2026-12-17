import Langlands.Ngo.Counting.CyclicCocycle
import Langlands.Ngo.Counting.LoopNormProof
import Langlands.Cohomology.Profinite.Dimension.Procyclic

namespace Langlands.Ngo.Counting

open Endoscopy.TwistedConjugacy Function

universe u v

variable {Γ : Type u} [Group Γ] {A : Type v} [CommGroup A] [MulDistribMulAction Γ A]

private lemma cocycle_one (z : Cocycle Γ A) : z.val 1 = 1 := by
  have h := z.property 1 1
  rw [mul_one, one_smul] at h
  exact (mul_left_cancel ((mul_one _).trans h) : 1 = z.val 1).symm

private lemma cocycle_power (z : Cocycle Γ A) (F : Γ) (m : ℕ) :
    z.val (F^m) = frobeniusNorm (MulDistribMulAction.toMulEquiv A F) (z.val F) m := by
  induction m with
  | zero => rw [pow_zero, cocycle_one, frobeniusNorm]
  | succ m ih => rw [pow_succ', z.property, ih, frobeniusNorm]; rfl

private lemma norm_mod (σ : A ≃* A) (a : A) (n : ℕ) (hn : frobeniusNorm σ a n = 1)
    (m : ℕ) : frobeniusNorm σ a (m % n) = frobeniusNorm σ a m := by
  have add (k : ℕ) : frobeniusNorm σ a (k+n) = frobeniusNorm σ a k := by
    rw [frobeniusNorm_add, hn]
    have h : IsFixedPt σ 1 := map_one σ
    rw [(h.iterate k).eq, mul_one]
  have mul (k : ℕ) : frobeniusNorm σ a (m % n + n*k) = frobeniusNorm σ a (m % n) := by
    induction k with
    | zero => simp
    | succ k ih => rw [Nat.mul_succ, ← Nat.add_assoc, add, ih]
  simpa only [Nat.mod_add_div] using (mul (m / n)).symm

private lemma power_action (F : Γ) (a : A) (m : ℕ) :
    (MulDistribMulAction.toMulEquiv A F)^[m] a = (F^m) • a := by
  induction m with
  | zero => simp
  | succ m ih => rw [iterate_succ_apply', ih, pow_succ', mul_smul]; rfl

private lemma norm_inertia (I : Subgroup Γ) [hi : I.Normal] (F : Γ) (a : A)
    (ha : a ∈ fixedGroup I A) (n : ℕ) :
    frobeniusNorm (MulDistribMulAction.toMulEquiv A F) a n ∈ fixedGroup I A := by
  induction n with
  | zero => exact (fixedGroup I A).one_mem
  | succ n ih =>
    rw [frobeniusNorm, MulDistribMulAction.toMulEquiv_apply]
    apply (fixedGroup I A).mul_mem ha
    intro i
    have h := ih ⟨_, hi.conj_mem' i.val i.property F⟩
    change (F⁻¹ * i.val * F) • (_ : A) = _ at h
    change i.val • (F • (_ : A)) = _
    rw [← mul_smul, show i.val * F = F * (F⁻¹ * i.val * F) by group, mul_smul, h]

variable [TopologicalSpace Γ] [IsTopologicalGroup Γ]

private lemma cyclic_exists (I : Subgroup Γ) [I.Normal] (F : Γ) (hF : IsFrobeniusLift I F)
    (hact : ∀ a : A, IsLocallyConstant (fun γ : Γ => γ • a))
    (a : A) (ha : a ∈ fixedGroup I A) (n : ℕ) (hn : 0 < n)
    (h : frobeniusNorm (MulDistribMulAction.toMulEquiv A F) a n = 1) :
    ∃! z : Cocycle Γ A, IsLocallyConstant z.val ∧ (∀ i : I, z.val i.val = 1) ∧ z.val F = a := by
  obtain ⟨v, hv, hvF, hvI⟩ := hF.2 n hn
  let _ : NeZero n := ⟨hn.ne'⟩
  let σ := MulDistribMulAction.toMulEquiv A F
  let c (γ : Γ) := frobeniusNorm σ a (v γ).toAdd.val
  have hc : IsLocallyConstant c := hv.comp (fun b => frobeniusNorm σ a b.toAdd.val)
  have hvp (m : ℕ) : (v (F^m)).toAdd = (m : ZMod n) := by
    rw [map_pow, hvF]
    change m • (1 : ZMod n) = _
    simp
  have hcp (m : ℕ) : c (F^m) = frobeniusNorm σ a m := by
    unfold c
    rw [hvp, ZMod.val_natCast, norm_mod σ a n h]
  have hcq {g k : Γ} (e : v g = v k) : c g = c k := by unfold c; rw [e]
  have hci (m : ℕ) (i : I) : c (F^m * i.val) = frobeniusNorm σ a m :=
    (hcq (by rw [map_mul, hvI, mul_one] : v (F^m * i.val) = v (F^m))).trans (hcp m)
  have cmul (g k : Γ) : c (g*k) = c g * g • c k := by
    suffices e : (fun x => c (x*k)) = (fun x => c x * x • c k) from congrFun e g
    apply Langlands.IsLocallyConstant.eq_of_eqOn_dense
      (hc.comp_continuous (continuous_id.mul continuous_const)) (hc.mul (hact (c k))) hF.1
    rintro _ ⟨m, i, rfl⟩
    let r := (v k).toAdd.val
    have hr : v (F^r) = v k := by
      apply Multiplicative.toAdd.injective
      rw [hvp, ZMod.natCast_zmod_val]
    have eq : v (F^m * i.val * k) = v (F^(m+r)) := by
      rw [pow_add, map_mul, map_mul, map_mul, hr, hvI, mul_one]
    change c (F^m * i.val * k) = c (F^m * i.val) * (F^m * i.val) • c k
    have hf : i.val • c k = c k := norm_inertia I F a ha r i
    rw [hcq eq, hcp, hci, mul_smul, hf, frobeniusNorm_add, power_action]
  refine ⟨⟨c, cmul⟩, ⟨hc, ?_, ?_⟩, ?_⟩
  · intro i
    change c i.val = 1
    unfold c
    simp [hvI, frobeniusNorm]
  · change c F = a
    simpa [frobeniusNorm] using hcp 1
  · rintro z ⟨hz, hi, he⟩
    apply Subtype.ext
    apply Langlands.IsLocallyConstant.eq_of_eqOn_dense hz hc hF.1
    rintro _ ⟨m, i, rfl⟩
    rw [z.property, hi, smul_one, mul_one, cocycle_power, he, hci]

/-- Evaluation and reconstruction of unramified locally constant cocycles. -/
theorem cyclicCocycle : CyclicCocycleStatement.{u,v} := by
  intro Γ _ _ _ _ I hI F hF A _ _ hact
  refine ⟨?_, cyclic_exists I F hF hact⟩
  intro z hz hi
  constructor
  · intro i
    have he := z.property F (F⁻¹ * i.val * F)
    rw [show F * (F⁻¹ * i.val * F) = i.val * F by group, z.property, hi i,
      hi ⟨_, hI.conj_mem' i.val i.property F⟩, smul_one, mul_one, one_mul] at he
    exact he
  · let H : Subgroup Γ := {
      carrier := {g | z.val g = 1}
      one_mem' := cocycle_one z
      mul_mem' := by
        intro x y hx hy
        change z.val (x*y) = 1
        rw [z.property, show z.val x = 1 from hx, show z.val y = 1 from hy, smul_one, one_mul]
      inv_mem' := by
        intro x hx
        have e := z.property x⁻¹ x
        rw [inv_mul_cancel, cocycle_one, show z.val x = 1 from hx, smul_one, mul_one] at e
        exact e.symm }
    obtain ⟨n, hn, e⟩ := ProfiniteCohomology.exists_pow_mem_of_isOpen H (hz.isOpen_fiber 1) F
    exact ⟨n, hn, (cocycle_power z F n).symm.trans e⟩

end Langlands.Ngo.Counting
