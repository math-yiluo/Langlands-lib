import Langlands.Stabilization.Descent.PGL2Involution
import Mathlib.FieldTheory.Galois.Infinite
import Mathlib.LinearAlgebra.Matrix.Trace

/-! # Centralizers and stable conjugacy at the projective involution -/

noncomputable section
namespace Langlands.Stabilization.Descent

open Matrix
open Matrix.ProjGenLinGroup (mk mk_surjective mk_eq_mk_iff mk_scalar)
open Covering.BrylinskiDeligne.PGL2ScalarGraph (swapMatrix_sq)

namespace PGL2Involution

variable {k : Type} [Field k]

private lemma M_val (k : Type) [Field k] : (M k).val = !![0, -1; 1, 0] := rfl

private lemma reflection_val (k : Type) [Field k] :
    (reflection k).val = !![1, 0; 0, -1] := rfl

private lemma epsilon_ne (k : Type) [Field k] : epsilon k ≠ 1 := by
  intro h
  rw [epsilon, ProjGenLinGroup.mk_eq_one,
    GeneralLinearGroup.mem_center_iff_val_mem_range_scalar] at h
  obtain ⟨x, hx⟩ := h
  simpa [M_val] using congrArg (fun A => A 1 0) hx

private lemma epsilon_sq (k : Type) [Field k] : epsilon k ^ 2 = 1 := by
  rw [epsilon, M, ← map_pow, swapMatrix_sq, mk_scalar]

private lemma upstairs_iff (g : GL2 k) : g ∈ upstairs k ↔
    ∃ a b : k, g.val = !![a, -b; b, a] := by
  rw [upstairs, Subgroup.mem_centralizer_singleton_iff, Units.ext_iff,
    Units.val_mul, Units.val_mul, M_val]
  constructor
  · intro hg
    have h₁ := congrArg (fun A => A 0 0) hg
    have h₂ := congrArg (fun A => A 1 0) hg
    simp [Matrix.mul_apply, Fin.sum_univ_two] at h₁ h₂
    refine ⟨g.val 0 0, g.val 1 0, ?_⟩
    exact (Matrix.eta_fin_two g.val).trans (by rw [h₁, h₂])
  · rintro ⟨a, b, h⟩
    rw [h]
    simp

/-- A projective class is in the torus exactly when its lift centralizes `M`. -/
lemma mk_mem_torus (g : GL2 k) : mk g ∈ torus k ↔ g ∈ upstairs k := by
  constructor
  · rintro ⟨x, hx, he⟩
    obtain ⟨z, hz, rfl⟩ := ProjGenLinGroup.mk_eq_mk_iff'.mp he
    exact (upstairs k).mul_mem hx (Subgroup.center_le_centralizer _ hz)
  · exact fun h => ⟨g, h, rfl⟩

private lemma reflection_conj (k : Type) [Field k] :
    reflection k * M k * (reflection k)⁻¹ = GeneralLinearGroup.scalar (Fin 2) (-1) * M k := by
  rw [mul_inv_eq_iff_eq_mul]
  apply Units.ext
  simp [Units.val_mul, reflection_val, M_val, GeneralLinearGroup.coe_scalar,
    Matrix.diagonal_fin_two]

private lemma scalar_conj (c : kˣ) :
    IsConj (M k) (GeneralLinearGroup.scalar (Fin 2) c * M k) ↔ c = 1 ∨ c = -1 := by
  constructor
  · intro h
    have hd := isConj_iff_eq.mp (GeneralLinearGroup.det.map_isConj h)
    have hc : c ^ 2 = 1 := by
      simpa [GeneralLinearGroup.det_scalar] using hd.symm
    have hs : (c : k) ^ 2 = 1 := by simpa using congrArg Units.val hc
    exact (sq_eq_one_iff.mp hs).imp (fun h => Units.ext h) (fun h => Units.ext h)
  · rintro (rfl | rfl)
    · rw [map_one, one_mul]
    · exact isConj_iff.mpr ⟨_, reflection_conj k⟩

private lemma mk_centralizes (g A : GL2 k) :
    mk g ∈ Subgroup.centralizer {mk A} ↔
      ∃ c : kˣ, g * A * g⁻¹ = GeneralLinearGroup.scalar (Fin 2) c * A := by
  rw [Subgroup.mem_centralizer_singleton_iff, ← mul_inv_eq_iff_eq_mul,
    ← map_inv, ← map_mul, ← map_mul, eq_comm, mk_eq_mk_iff]
  exact exists_congr fun c => by rw [GeneralLinearGroup.scalar_commute, eq_comm]

private lemma torus_le_full (k : Type) [Field k] : torus k ≤ full k := by
  rintro _ ⟨g, hg, rfl⟩
  apply Subgroup.mem_centralizer_singleton_iff.mpr
  simpa only [map_mul, epsilon] using congrArg mk (Subgroup.mem_centralizer_singleton_iff.mp hg)

private lemma reflection_mem (k : Type) [Field k] : mk (reflection k) ∈ full k :=
  (mk_centralizes _ _).mpr ⟨_, reflection_conj k⟩

private lemma full_iff (g : PGL2 k) : g ∈ full k ↔
    g ∈ torus k ∨ g * mk (reflection k) ∈ torus k := by
  constructor
  · obtain ⟨x, rfl⟩ := mk_surjective g
    intro hx
    obtain ⟨c, hc⟩ := (mk_centralizes x (M k)).mp hx
    rcases (scalar_conj c).mp (isConj_iff.mpr ⟨x, hc⟩) with rfl | rfl
    · left
      rw [mk_mem_torus, upstairs, Subgroup.mem_centralizer_singleton_iff,
        ← mul_inv_eq_iff_eq_mul]
      simpa using hc
    · right
      rw [← map_mul, mk_mem_torus, upstairs, Subgroup.mem_centralizer_singleton_iff,
        ← mul_inv_eq_iff_eq_mul]
      let z := GeneralLinearGroup.scalar (Fin 2) (-1 : kˣ)
      calc
        _ = x * (reflection k * M k * (reflection k)⁻¹) * x⁻¹ := by
          simp only [_root_.mul_inv_rev, mul_assoc]
        _ = z * (x * M k * x⁻¹) := by
          rw [reflection_conj, ← mul_assoc x, ← GeneralLinearGroup.scalar_commute]
          simp only [z, mul_assoc]
        _ = M k := by
          rw [hc, ← mul_assoc]
          simp [z, ← map_mul]
  · rintro (h | h)
    · exact torus_le_full k h
    · exact ((full k).mul_mem_cancel_right (reflection_mem k)).mp (torus_le_full k h)

private lemma reflection_inverts {g : PGL2 k} (hg : g ∈ torus k) :
    mk (reflection k) * g * (mk (reflection k))⁻¹ = g⁻¹ := by
  obtain ⟨x, hx, rfl⟩ := hg
  obtain ⟨a, b, he⟩ := (upstairs_iff x).mp hx
  have hi : (reflection k)⁻¹ = reflection k := Units.ext rfl
  rw [← mul_eq_one_iff_eq_inv, ← map_inv, hi, ← map_mul, ← map_mul, ← map_mul,
    ProjGenLinGroup.mk_eq_one, GeneralLinearGroup.mem_center_iff_val_mem_range_scalar]
  refine ⟨a * a + b * b, ?_⟩
  simp [Units.val_mul, Matrix.diagonal_fin_two, reflection_val, he, mul_comm, add_comm]

private lemma reflection_out (k : Type) [Field k] [CharZero k] :
    mk (reflection k) ∉ torus k := by
  rw [mk_mem_torus, upstairs_iff]
  rintro ⟨a, b, h⟩
  have h₀ := congrArg (fun A => A 0 0) h
  have h₁ := congrArg (fun A => A 1 1) h
  simp [reflection_val] at h₀ h₁
  exact absurd (h₀.trans h₁.symm) (by norm_num)

private lemma components_card (k : Type) [Field k] [CharZero k] : Nat.card (Components k) = 2 := by
  change (torus k).relIndex (full k) = 2
  exact Subgroup.relIndex_eq_two_iff_exists_notMem_and.mpr
    ⟨_, reflection_mem k, reflection_out k, fun g hg => ((full_iff g).mp hg).symm⟩

/-- The lift has the same centralizer throughout the chart, including at zero. -/
lemma commutes_nearby (g : GL2 k) (t : k) (h : t ^ 2 + 1 ≠ 0) :
    g * nearby k t h = nearby k t h * g ↔ g ∈ upstairs k := by
  have he : (nearby k t h).val = Matrix.scalar (Fin 2) t + (M k).val := by
    change !![t, -1; 1, t] = _
    ext i j
    fin_cases i <;> fin_cases j <;> simp [M_val]
  rw [upstairs, Subgroup.mem_centralizer_singleton_iff, Units.ext_iff, Units.ext_iff,
    Units.val_mul, Units.val_mul, Units.val_mul, Units.val_mul, he, Matrix.mul_add,
    Matrix.add_mul, Matrix.scalar_comm t (Commute.all t), add_right_inj]

private lemma nearby_centralizer [CharZero k] (t : k) (h : t ^ 2 + 1 ≠ 0) (ht : t ≠ 0) :
    Subgroup.centralizer {mk (nearby k t h)} = torus k := by
  ext x
  obtain ⟨g, rfl⟩ := mk_surjective x
  rw [mk_centralizes, mk_mem_torus, ← commutes_nearby g t h, ← mul_inv_eq_iff_eq_mul]
  constructor
  · rintro ⟨c, hc⟩
    have ht' : (nearby k t h).val.trace ≠ 0 := by
      change Matrix.trace !![t, -1; 1, t] ≠ 0
      simpa [trace_fin_two, ← two_mul] using mul_ne_zero (two_ne_zero : (2 : k) ≠ 0) ht
    have he := congrArg (fun x : GL2 k => x.val.trace) hc
    simp only [Units.val_mul, trace_units_conj, GeneralLinearGroup.coe_scalar, scalar_apply,
      ← smul_eq_diagonal_mul, trace_smul, smul_eq_mul] at he
    have hone : c = 1 := Units.ext ((mul_right_cancel₀ ht') (he.symm.trans (one_mul _).symm))
    simpa [hone] using hc
  · exact fun he => ⟨1, by rw [map_one, one_mul, he]⟩

private lemma noncommuting (k : Type) [Field k] [CharZero k] :
    ∃ g ∈ torus k, ¬ Commute (mk (reflection k)) g := by
  have h : (1 : k) ^ 2 + 1 ≠ 0 := by norm_num
  refine ⟨mk (nearby k 1 h), ?_, ?_⟩
  · rw [mk_mem_torus, ← commutes_nearby _ 1 h]
  · intro hc
    apply reflection_out k
    rw [← nearby_centralizer 1 h one_ne_zero]
    exact Subgroup.mem_centralizer_singleton_iff.mpr hc.eq

/-- A nonscalar square root of `-I` admits a basis of the form `(v, Nv)`. -/
private lemma cyclic_basis (N : GL2 k) (hne : mk N ≠ 1) (hs : N ^ 2 = M k ^ 2) :
    ∃ X : GL2 k, X * M k = N * X := by
  let B (v : Fin 2 → k) := Matrix.of fun i => ![v i, (N.val *ᵥ v) i]
  have hv : ∃ v, (B v).det ≠ 0 := by
    by_cases h₁ : N.val 1 0 = 0
    · by_cases h₂ : N.val 0 1 = 0
      · refine ⟨![1, 1], ?_⟩
        intro he
        simp [B, det_fin_two, mulVec, dotProduct, Fin.sum_univ_two, h₁, h₂, sub_eq_zero] at he
        apply hne
        rw [ProjGenLinGroup.mk_eq_one, GeneralLinearGroup.mem_center_iff_val_mem_range_scalar]
        refine ⟨N.val 0 0, ?_⟩
        ext i j
        fin_cases i <;> fin_cases j <;> simp [h₁, h₂, he]
      · exact ⟨![0, 1], by simp [B, det_fin_two, mulVec, dotProduct, Fin.sum_univ_two, h₂]⟩
    · exact ⟨![1, 0], by simp [B, det_fin_two, mulVec, dotProduct, Fin.sum_univ_two, h₁]⟩
  obtain ⟨v, h⟩ := hv
  have hsq : N.val * N.val = -1 := by
    rw [pow_two, M, swapMatrix_sq] at hs
    simpa only [Units.val_mul, GeneralLinearGroup.coe_scalar, Units.val_neg, Units.val_one,
      map_neg, map_one] using congrArg Units.val hs
  have hvv : N.val *ᵥ N.val *ᵥ v = -v := by rw [mulVec_mulVec, hsq, neg_mulVec, one_mulVec]
  refine ⟨GeneralLinearGroup.mkOfDetNeZero (B v) h, Units.ext ?_⟩
  change B v * (M k).val = N.val * B v
  ext i j
  fin_cases j
  · simp [B, M_val, Matrix.mul_apply, Fin.sum_univ_two, mulVec, dotProduct]
  · simpa [B, M_val, Matrix.mul_apply, Fin.sum_univ_two, mulVec, dotProduct] using
      (congrFun hvv i).symm

section BaseChange

variable {L : Type} [Field L]

private lemma gl_inj (f : k →+* L) : Function.Injective (GeneralLinearGroup.map (n := Fin 2) f) := by
  intro x y he
  exact Units.ext (Matrix.map_injective f.injective (show x.val.map f = y.val.map f from
    congrArg Units.val he))

private lemma pgl_inj (f : k →+* L) : Function.Injective (ProjGenLinGroup.map (n := Fin 2) f) := by
  apply (injective_iff_map_eq_one _).mpr
  intro x
  obtain ⟨g, rfl⟩ := mk_surjective x
  rw [ProjGenLinGroup.map_mk, ProjGenLinGroup.mk_eq_one, ProjGenLinGroup.mk_eq_one,
    Subgroup.mem_center_iff, Subgroup.mem_center_iff]
  intro hg y
  apply gl_inj f
  rw [map_mul, map_mul, hg]

private lemma map_M (f : k →+* L) : GeneralLinearGroup.map f (M k) = M L := by
  apply GeneralLinearGroup.ext
  intro i j
  fin_cases i <;> fin_cases j <;> simp [GeneralLinearGroup.map_apply, M_val]

private lemma map_nearby (f : k →+* L) (t : k) (h : t ^ 2 + 1 ≠ 0) :
    GeneralLinearGroup.map f (nearby k t h) = nearby L (f t)
      (by simpa only [map_add, map_pow, map_one] using (map_ne_zero f).mpr h) := by
  apply GeneralLinearGroup.ext
  intro i j
  change f (!![t, -1; 1, t] i j) = !![f t, -1; 1, f t] i j
  fin_cases i <;> fin_cases j <;> simp

variable [Algebra k L]

private lemma gl_fixed (σ : L ≃ₐ[k] L) (g : GL2 k) :
    GeneralLinearGroup.map σ.toRingEquiv.toRingHom (GeneralLinearGroup.map (algebraMap k L) g) =
      GeneralLinearGroup.map (algebraMap k L) g := by
  apply GeneralLinearGroup.ext
  intro i j
  exact σ.commutes _

private lemma gl_descend [IsGalois k L] (A : GL2 L)
    (ha : ∀ σ : L ≃ₐ[k] L, GeneralLinearGroup.map σ.toRingEquiv.toRingHom A = A) :
    ∃ N : GL2 k, GeneralLinearGroup.map (algebraMap k L) N = A := by
  have entries (i j : Fin 2) : A.val i j ∈ Set.range (algebraMap k L) := by
    apply (InfiniteGalois.mem_range_algebraMap_iff_fixed _).mpr
    exact fun σ => congrArg (fun g : GL2 L => g.val i j) (ha σ)
  choose b hb using entries
  let B := Matrix.of b
  have he : (algebraMap k L).mapMatrix B = A.val := Matrix.ext fun i j => hb i j
  have hd : B.det ≠ 0 := by
    intro h
    apply GeneralLinearGroup.det_ne_zero A
    rw [← he, ← RingHom.map_det, h, map_zero]
  exact ⟨GeneralLinearGroup.mkOfDetNeZero B hd, Units.ext he⟩

end BaseChange

/-- Two conjugators give the same conjugate exactly when their ratio centralizes. -/
private lemma conj_change {G : Type} [Group G] (x y a : G) :
    x * y⁻¹ * a = a * (x * y⁻¹) ↔ y⁻¹ * a * y = x⁻¹ * a * x := by
  rw [mul_assoc x, ← mul_assoc a, ← eq_inv_mul_iff_mul_eq, ← mul_assoc x⁻¹,
    eq_mul_inv_iff_mul_eq, mul_assoc x⁻¹]

/-- The torus condition fixes a genuine matrix conjugate, even at parameter zero. -/
private lemma descend_M [CharZero k] (Y : GL2 (AlgebraicClosure k))
    (hY : ∀ σ : AlgebraicClosure k ≃ₐ[k] AlgebraicClosure k,
      mk Y * (ProjGenLinGroup.map σ.toRingEquiv.toRingHom (mk Y))⁻¹ ∈ torus (AlgebraicClosure k)) :
    ∃ X : GL2 k, Y * GeneralLinearGroup.map (algebraMap k (AlgebraicClosure k)) X ∈
      upstairs (AlgebraicClosure k) := by
  let L := AlgebraicClosure k
  let f := algebraMap k L
  have : IsGalois k L := ⟨⟩
  have fixed (σ : L ≃ₐ[k] L) :
      GeneralLinearGroup.map σ.toRingEquiv.toRingHom (Y⁻¹ * M L * Y) = Y⁻¹ * M L * Y := by
    have h := hY σ
    rw [ProjGenLinGroup.map_mk, ← map_inv, ← map_mul, mk_mem_torus, upstairs,
      Subgroup.mem_centralizer_singleton_iff, conj_change] at h
    rw [map_mul, map_mul, map_inv, map_M]
    exact h
  obtain ⟨N, hN⟩ := gl_descend (Y⁻¹ * M L * Y) fixed
  have hne : mk N ≠ 1 := by
    intro hn
    have he := congrArg (ProjGenLinGroup.map f) hn
    rw [ProjGenLinGroup.map_mk, hN, map_mul, map_mul, map_inv, map_one] at he
    apply epsilon_ne L
    exact (conj_eq_one_iff (a := (mk Y)⁻¹)).mp (by rw [inv_inv]; exact he)
  have hsq : N ^ 2 = M k ^ 2 := by
    apply gl_inj f
    rw [map_pow, map_pow, hN, map_M]
    have hm : M L ^ 2 = GeneralLinearGroup.scalar (Fin 2) (-1 : Lˣ) := swapMatrix_sq _
    have hc := conj_pow (i := 2) (a := Y⁻¹) (b := M L)
    rw [inv_inv, hm, ← GeneralLinearGroup.scalar_commute, inv_mul_cancel_right] at hc
    exact hc.trans hm.symm
  obtain ⟨X, hx⟩ := cyclic_basis N hne hsq
  refine ⟨X, ?_⟩
  have hX := congrArg (GeneralLinearGroup.map f) hx
  rw [map_mul, map_mul, map_M, hN] at hX
  change Y * GeneralLinearGroup.map f X ∈ upstairs L
  rw [upstairs, Subgroup.mem_centralizer_singleton_iff, mul_assoc, hX]
  simp [mul_assoc]

private lemma stable_iff [CharZero k] (t : k) (h : t ^ 2 + 1 ≠ 0) (b : PGL2 k) :
    Stable k (mk (nearby k t h)) b ↔ IsConj (mk (nearby k t h)) b := by
  let L := AlgebraicClosure k
  let f := algebraMap k L
  let j : PGL2 k →* PGL2 L := ProjGenLinGroup.map f
  rw [isConj_iff]
  constructor
  · rintro ⟨y, hy, hσ⟩
    obtain ⟨Y, rfl⟩ := mk_surjective y
    obtain ⟨X, hx⟩ := descend_M Y hσ
    have hc : Y * GeneralLinearGroup.map f X * GeneralLinearGroup.map f (nearby k t h) =
        GeneralLinearGroup.map f (nearby k t h) * (Y * GeneralLinearGroup.map f X) := by
      rw [map_nearby, commutes_nearby]
      exact hx
    have he := (conj_change Y (GeneralLinearGroup.map f X)⁻¹
      (GeneralLinearGroup.map f (nearby k t h))).mp (by rw [inv_inv]; exact hc)
    rw [inv_inv] at he
    refine ⟨mk X, pgl_inj f ?_⟩
    rw [map_mul, map_mul, map_inv, ProjGenLinGroup.map_mk, ProjGenLinGroup.map_mk,
        ← map_inv, ← map_mul, ← map_mul, he, map_mul, map_mul, map_inv]
    exact hy
  · rintro ⟨x, rfl⟩
    refine ⟨(j x)⁻¹, ?_, ?_⟩
    · change ((j x)⁻¹)⁻¹ * j _ * (j x)⁻¹ = j _
      rw [inv_inv, map_mul, map_mul, map_inv]
    · intro σ
      have he : ProjGenLinGroup.map σ.toRingEquiv.toRingHom (j x) = j x := by
        obtain ⟨X, rfl⟩ := mk_surjective x
        exact congrArg mk (gl_fixed σ X)
      rw [map_inv, he, mul_inv_cancel]
      exact (torus L).one_mem

end PGL2Involution

open PGL2Involution

/-- The full centralizer has two field-point components, and the stable class
of each point on the chart consists of a single rational conjugacy class. -/
theorem pgl2Involution : PGL2InvolutionStatement := by
  intro k _ _
  refine ⟨epsilon_ne k, epsilon_sq k, upstairs_iff, scalar_conj, reflection_conj k,
    ⟨reflection_out k, full_iff, fun _ hg => reflection_inverts hg, noncommuting k⟩,
    components_card k, fun t h => ⟨?_, nearby_centralizer t h, stable_iff t h⟩⟩
  rintro rfl
  exact congrArg mk (show nearby k 0 h = M k from Units.ext rfl)

end Langlands.Stabilization.Descent
