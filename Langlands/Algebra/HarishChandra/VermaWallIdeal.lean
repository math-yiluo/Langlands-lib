import Langlands.Algebra.HarishChandra.BorelIndependence
import Langlands.Algebra.HarishChandra.SplitCartanWeyl

/-! # Changing a mirror Verma ideal modulo a two-sided ideal -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Algebra.HarishChandra

open Langlands.Algebra.UniversalEnveloping LieAlgebra LieModule

attribute [local instance 100] LieRing.ofAssociativeRing

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L]

local notation "U" => UniversalEnvelopingAlgebra ℂ L
local notation "ι" => UniversalEnvelopingAlgebra.ι ℂ

namespace WallCrossing

private theorem kill_mul (D : Module.End ℂ U) (hd : ∀ a b, D (a * b) = D a * b + a * D b)
    {a b : U} {m n : ℕ} (ha : (D ^ m) a = 0) (hb : (D ^ n) b = 0) :
    (D ^ (m + n)) (a * b) = 0 := by
  induction m generalizing a n b with
  | zero => simp at ha; simp [ha]
  | succ m ih =>
    induction n generalizing b with
    | zero => simp at hb; simp [hb]
    | succ n ih' =>
      rw [pow_succ, Module.End.mul_apply] at ha hb
      rw [Nat.add_succ, pow_succ, Module.End.mul_apply, hd, map_add, ih' hb, add_zero,
        Nat.succ_add, ← Nat.add_succ]
      exact ih ha (by rw [pow_succ, Module.End.mul_apply, hb])

private theorem kill_commutator (f : L) (hf : IsNilpotent (ad ℂ L f)) (u : U) :
    ∃ n : ℕ, (commutatorMap f ^ n) u = 0 := by
  obtain ⟨t, rfl⟩ : ∃ t, UniversalEnvelopingAlgebra.mkAlgHom ℂ L t = u :=
    RingCon.mkₐ_surjective (α := ℂ) _ u
  induction t using TensorAlgebra.induction with
  | algebraMap a =>
    refine ⟨1, ?_⟩
    rw [pow_one, AlgHom.commutes, commutatorMap_apply, Algebra.commutes, sub_self]
  | «ι» x =>
    obtain ⟨n, hn⟩ := hf
    refine ⟨n, ?_⟩
    change (commutatorMap f ^ n) (ι x) = 0
    have he : (commutatorMap f ^ n) (ι x) = ι ((ad ℂ L f ^ n) x) := by
      clear hn
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply,
          ih, commutatorMap_ι, ad_apply]
    rw [he, hn, LinearMap.zero_apply, map_zero]
  | add a b ha hb =>
    obtain ⟨m, hm⟩ := ha
    obtain ⟨n, hn⟩ := hb
    refine ⟨m+n, ?_⟩
    rw [map_add, map_add]
    apply add_eq_zero_iff_eq_neg.mpr
    conv_lhs => rw [add_comm, pow_add, Module.End.mul_apply, hm, map_zero]
    rw [pow_add, Module.End.mul_apply, hn, map_zero, neg_zero]
  | mul a b ha hb =>
    obtain ⟨m, hm⟩ := ha
    obtain ⟨n, hn⟩ := hb
    rw [map_mul]
    exact ⟨_, kill_mul _ (commutatorMap_mul f) hm hn⟩

private theorem clear_factor {f : L} (hf : IsNilpotent (ad ℂ L f)) (K : Submodule ℂ U)
    (hr : ∀ a ∈ K, ∀ b : U, a*b ∈ K) {u : U}
    (hu : ∀ m : ℕ, (commutatorMap f ^ m) u ∈ K) :
    ∃ n : ℕ, ∃ v ∈ K, u * ι f ^ n = ι f * v := by
  obtain ⟨n, hn⟩ := kill_commutator f hf u
  induction n generalizing u with
  | zero => simp at hn; exact ⟨0, 0, K.zero_mem, by simp [hn]⟩
  | succ n ih =>
    rw [pow_succ, Module.End.mul_apply] at hn
    obtain ⟨m, v, hv, he⟩ := ih (fun i => by simpa only [pow_succ, Module.End.mul_apply] using hu (i+1)) hn
    have h : u ∈ K := by simpa using hu 0
    refine ⟨m+1, u * ι f ^ m - v, K.sub_mem (hr u h _) hv, ?_⟩
    rw [pow_succ', mul_sub, ← he, commutatorMap_apply, sub_mul, ← mul_assoc, ← mul_assoc]
    abel

private theorem clear_power {f : L} (hf : IsNilpotent (ad ℂ L f)) (m : ℕ) (u : U) :
    ∃ n : ℕ, ∃ v : U, u * ι f ^ n = ι f ^ m * v := by
  induction m generalizing u with
  | zero => exact ⟨0, u, by simp⟩
  | succ m ih =>
    obtain ⟨a, y, -, ey⟩ := clear_factor hf ⊤ (by simp) (u := u) (by simp)
    obtain ⟨b, z, ez⟩ := ih y
    exact ⟨a+b, z, by rw [pow_add, ← mul_assoc, ey, mul_assoc, ez, pow_succ', mul_assoc]⟩

private def crossingSpace (f : L) (K : Submodule ℂ U) (hr : ∀ a ∈ K, ∀ b : U, a*b ∈ K) : Submodule ℂ U where
  carrier := {z | ∃ n : ℕ, ∃ u ∈ K, ∃ v : U, z * ι f ^ n = ι f * (u + v * ι f ^ n)}
  zero_mem' := ⟨0, 0, K.zero_mem, 0, by simp⟩
  add_mem' := by
    rintro a b ⟨m, u, hu, v, he⟩ ⟨n, p, hp, q, he'⟩
    refine ⟨m+n, u * ι f ^ n + p * ι f ^ m, K.add_mem (hr _ hu _) (hr _ hp _), v+q, ?_⟩
    have ha := congrArg (· * ι f ^ n) he
    have hb := congrArg (· * ι f ^ m) he'
    simp only [mul_assoc, add_mul, ← pow_add, add_comm n m] at ha hb
    rw [add_mul, ha, hb, ← mul_add, add_mul]
    congr 1
    abel
  smul_mem' := by
    rintro c a ⟨n, u, hu, v, he⟩
    exact ⟨n, c • u, K.smul_mem c hu, c • v, by rw [smul_mul_assoc, he,
      smul_mul_assoc, ← smul_add, mul_smul_comm]⟩

variable {f : L} {K : Submodule ℂ (UniversalEnvelopingAlgebra ℂ L)}

private theorem crossingSpace_mul (hf : IsNilpotent (ad ℂ L f))
    (hr : ∀ a ∈ K, ∀ b : U, a*b ∈ K) :
    ∀ a ∈ crossingSpace f K hr, ∀ b : U, a*b ∈ crossingSpace f K hr := by
  rintro a ⟨m, u, hu, v, he⟩ b
  obtain ⟨n, w, hw⟩ := clear_power hf m b
  refine ⟨n, u*w, hr _ hu _, v*b, ?_⟩
  rw [mul_assoc, hw, ← mul_assoc, he, mul_assoc, add_mul, mul_assoc v, mul_assoc, hw]

private theorem crossingSpace_one (hf : IsNilpotent (ad ℂ L f))
    (hr : ∀ a ∈ K, ∀ b : U, a*b ∈ K) (h1 : 1 ∈ crossingSpace f K hr) :
    ∃ (m : ℕ) (v : U), ι f ^ m - v * ι f ^ (m+1) ∈ K := by
  obtain ⟨n, u, hu, v, he⟩ := h1
  rw [one_mul] at he
  let w := ι f ^ n - (u + v * ι f ^ n) * ι f
  have hw : ι f * w = 0 := by
    dsimp [w]
    rw [mul_sub, ← mul_assoc, ← he, ← pow_succ, ← pow_succ', sub_self]
  obtain ⟨k, hk⟩ := kill_commutator f hf w
  have heq : ∀ j : ℕ, (commutatorMap f ^ j) w = (-1 : ℂ)^j • (w * ι f ^ j) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
      rw [pow_succ', Module.End.mul_apply, ih, map_smul, commutatorMap_apply, ← mul_assoc,
        hw, zero_mul, zero_sub, mul_assoc, ← pow_succ, pow_succ (-1 : ℂ), mul_smul, neg_one_smul]
  rw [heq, smul_eq_zero_iff_right (pow_ne_zero k (neg_ne_zero.mpr one_ne_zero))] at hk
  dsimp [w] at hk
  simp only [sub_mul, add_mul, mul_assoc, ← pow_succ', ← pow_add, sub_eq_zero] at hk
  refine ⟨n+k, v, ?_⟩
  rw [hk, show n + (k+1) = n+k+1 from rfl, add_sub_cancel_right]
  exact hr _ hu _

private theorem separate_sum {Ix : Type*} (D : Module.End ℂ U)
    (hK : ∀ a ∈ K, D a ∈ K) (z : U) (t : ℂ) (hz : D z = t • z)
    (s : Finset Ix) (c : Ix → ℂ) (y : Ix → U)
    (hy : ∀ i ∈ s, D (y i) = c i • y i) (hc : ∀ i ∈ s, c i ≠ t)
    (hs : z - ∑ i ∈ s, y i ∈ K) : z ∈ K := by
  classical
  induction s using Finset.induction_on generalizing y with
  | empty => simpa using hs
  | @insert a s ha ih =>
    have h := K.sub_mem (hK _ hs) (K.smul_mem (c a) hs)
    rw [Finset.sum_insert ha, map_sub, map_add, hz, hy a (by simp), smul_sub, smul_add,
      map_sum, Finset.smul_sum] at h
    let b := t - c a
    have hb : b ≠ 0 := sub_ne_zero.mpr (hc a (by simp)).symm
    apply ih (fun i => b⁻¹ • ((c i - c a) • y i))
    · intro i hi
      rw [map_smul, map_smul, hy i (by simp [hi]), smul_comm (c i - c a), smul_comm b⁻¹]
    · exact fun i hi => hc i (by simp [hi])
    · have h' : b • z - ∑ i ∈ s, ((c i - c a) • y i) ∈ K := by
        simp_rw [sub_smul, Finset.sum_sub_distrib]
        rw [show b = t - c a from rfl, sub_smul]
        have he : ∑ i ∈ s, D (y i) = ∑ i ∈ s, c i • y i :=
          Finset.sum_congr rfl fun i hi => hy i (by simp [hi])
        rw [he] at h
        convert h using 1
        abel
      simpa only [smul_sub, smul_smul, inv_mul_cancel₀ hb, one_smul, Finset.smul_sum]
        using K.smul_mem b⁻¹ h'

variable [FiniteDimensional ℂ L] {H : LieSubalgebra ℂ L} {X X' : H} {α : H →ₗ[ℂ] ℂ}
    {e : L} {h : H} (W : WallCrossing X X' α e f h) (hC : IsSplitCartan H)

include W hC in
private theorem separate_pow (hX : IsRealRegular H X) (ν : H →ₗ[ℂ] ℂ)
    (hr : ∀ a ∈ K, ∀ b : U, a*b ∈ K) (hv : vermaIdeal H X ν ≤ K) (m : ℕ) (v : U)
    (hm : ι f ^ m - v * ι f ^ (m+1) ∈ K) : ι f ^ m ∈ K := by
  classical
  obtain ⟨B⟩ := hC.nonempty_sortedWeightBasis hX
  have hk : ∀ a ∈ K, commutatorMap (X : L) a ∈ K := by
    intro a ha
    have hx := hv (cartan_mul_mem_vermaIdeal X ν X a)
    rw [sub_mul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at hx
    have ha' := K.add_mem hx (K.smul_mem (ν X) ha)
    rw [sub_add_cancel] at ha'
    exact K.sub_mem ha' (hr _ ha _)
  have hp := sub_vermaProjection_mem B.b B.w B.lie_eq X (B.param ν) B.zero B.antitone v
  rw [B.basisVermaIdeal_eq hC.isLieAbelian] at hp
  have hm' := K.add_mem hm (hr _ (hv hp) (ι f ^ (m+1)))
  rw [sub_mul, ← add_sub_assoc, sub_add_cancel] at hm'
  obtain ⟨r, hs, he⟩ := (Finsupp.mem_span_image_iff_linearCombination ℂ).mp
    (vermaProjection_mem_realNegativeLetterSpan B.b B.w X (B.param ν) v)
  rw [← he, Finsupp.linearCombination_apply, Finsupp.sum, Finset.sum_mul] at hm'
  refine separate_sum (commutatorMap (X : L)) hk _ _
    (commutatorMap_ι_pow_of_mem_weightSpace W.mem_f X m) r.support
    (fun i => monomialRootWeight B.w i X + ((m+1 : ℕ) : ℂ) * (-⇑α) X) _ ?_ ?_ hm'
  · intro i _
    rw [commutatorMap_mul, map_smul, orderedPBWBasisOf_apply,
      commutatorMap_orderedPBWMonomial B.b B.w B.lie_eq,
      commutatorMap_ι_pow_of_mem_weightSpace W.mem_f, smul_comm (r i),
      smul_mul_assoc, mul_smul_comm, add_smul]
  · intro i hi heq
    have heq' : monomialRootWeight B.w i X = α X := by
      simp only [Pi.neg_apply, Nat.cast_add, Nat.cast_one] at heq
      linear_combination heq
    have hle : (monomialRootWeight B.w i X).re ≤ 0 := by
      rw [realWeight_sum]
      refine Finset.sum_nonpos fun j _ => ?_
      by_cases hj : i j = 0
      · simp [hj]
      exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (hs hi j hj).le
    rw [heq'] at hle
    exact W.pos.not_ge hle

include W in
omit [FiniteDimensional ℂ L] in
private theorem pow_not_mem (ν : H →ₗ[ℂ] ℂ) (hν : ∀ m : ℕ, ν h ≠ -(m : ℂ))
    (hr : ∀ a ∈ K, ∀ b : U, a*b ∈ K) (hv : vermaIdeal H X ν ≤ K) (h1 : 1 ∉ K) :
    ∀ m : ℕ, ι f ^ m ∉ K := by
  intro m
  induction m with
  | zero => rwa [pow_zero]
  | succ m ih =>
    intro hm
    have he := hr _ hm (ι e)
    rw [pow_succ_mul_ι_e α W.mem_f W.lie_ef W.apply_h m,
      pow_mul_ι_cartan α W.mem_f h m, W.apply_h] at he
    have hp := hv (positive_mul_mem_vermaIdeal X ν (mem_positiveRootSubmodule W.pos W.mem_e)
      (ι f ^ (m+1)))
    have ht := hv (cartan_mul_mem_vermaIdeal X ν h (ι f ^ m))
    rw [sub_mul, Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul] at ht
    have hne : -((m : ℂ) + 1) * (ν h + m) ≠ 0 :=
      mul_ne_zero (neg_ne_zero.mpr (Nat.cast_add_one_ne_zero m))
        (mt eq_neg_of_add_eq_zero_left (hν m))
    apply ih
    apply (K.smul_mem_iff hne).mp
    convert K.add_mem (K.sub_mem he hp) (K.smul_mem ((m : ℂ) + 1) ht) using 1
    module

include W hC in
/-- A mirror Verma quotient survives the change of positive system modulo a
fixed two-sided ideal if the crossing root acts along an infinite string. -/
theorem one_not_mem_sup_vermaIdeal (hX : IsRealRegular H X) (ν : H →ₗ[ℂ] ℂ)
    (hν : ∀ m : ℕ, ν h ≠ -(m : ℂ)) (I : Submodule ℂ U)
    (hl : ∀ a ∈ I, ∀ b : U, b*a ∈ I) (hr : ∀ a ∈ I, ∀ b : U, a*b ∈ I)
    (h1 : 1 ∉ I ⊔ vermaIdeal H X ν) : 1 ∉ I ⊔ vermaIdeal H X' (ν - α) := by
  let : IsLieAbelian H := hC.isLieAbelian
  have hf : IsNilpotent (ad ℂ L f) := isNilpotent_ad_of_mem_rootSpace H
    (neg_ne_zero.mpr W.alpha_ne_zero) (weightSpace_le_genWeightSpace L _ W.mem_f)
  let S := I ⊔ vermaIdeal H X ν
  have hs : ∀ a ∈ S, ∀ b : U, a*b ∈ S := fun _ ha b => sup_mul_mem hr
    (fun _ hx y => vermaIdeal_mul_mem X ν hx y) ha b
  let J := crossingSpace f S hs
  have hc : ∀ a : U, (∀ n : ℕ, (commutatorMap f ^ n) a ∈ S) → a ∈ J := by
    intro a ha
    obtain ⟨n, v, hv, he⟩ := clear_factor hf S hs ha
    exact ⟨n, v, hv, 0, by simpa using he⟩
  have hi : I ≤ J := by
    intro a ha
    apply hc
    intro n
    apply Submodule.mem_sup_left
    induction n with
    | zero => simpa using ha
    | succ n ih =>
      rw [pow_succ', Module.End.mul_apply, commutatorMap_apply]
      exact I.sub_mem (hl _ ih _) (hr _ ih _)
  have hv : vermaIdeal H X' (ν - α) ≤ J := by
    intro a ha
    rw [← one_mul a]
    refine mul_mem_of_mem_vermaIdeal _ _ J (crossingSpace_mul hf hs) 1 ?_ ?_ ha
    · intro x hx
      obtain ⟨p, hp, q, hq, rfl⟩ := Submodule.mem_sup.mp (W.positiveRootSubmodule_le' hx)
      rw [one_mul, map_add]
      apply J.add_mem
      · apply hc
        intro n
        have hn : ∃ t ∈ commonPositiveSubmodule X X', (commutatorMap f ^ n) (ι p) = ι t := by
          induction n with
          | zero => exact ⟨p, hp, by simp⟩
          | succ n ih =>
            obtain ⟨t, ht, et⟩ := ih
            exact ⟨_, W.lie_f_mem hC ht, by rw [pow_succ', Module.End.mul_apply, et, commutatorMap_ι]⟩
        obtain ⟨t, ht, et⟩ := hn
        rw [et, ← mul_one (ι t)]
        exact Submodule.mem_sup_right (positive_mul_mem_vermaIdeal _ _
          (commonPositiveSubmodule_le X X' ht) _)
      · obtain ⟨c, rfl⟩ := W.exists_smul_f hC hq
        rw [map_smul]
        exact J.smul_mem _ (show ι f ∈ J from ⟨0, 0, S.zero_mem, 1, by simp⟩)
    · intro y
      rw [one_mul]
      have hy := cartan_mul_mem_vermaIdeal X ν y 1
      rw [mul_one] at hy
      refine ⟨1, _, Submodule.mem_sup_right hy, 0, ?_⟩
      simpa only [zero_mul, add_zero, Nat.cast_one, one_smul, sub_add_cancel, pow_one] using
        (pow_mul_cartan_sub α W.mem_f 1 (ν - α) y).symm
  intro hbad
  obtain ⟨m, v, hm⟩ := crossingSpace_one hf hs ((sup_le hi hv) hbad)
  exact W.pow_not_mem ν hν hs le_sup_right h1 m (W.separate_pow hC hX ν hs le_sup_right m v hm)

end WallCrossing
end Langlands.Algebra.HarishChandra
