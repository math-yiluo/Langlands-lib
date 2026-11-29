import Langlands.Algebra.CentralSimple.UnitaryPoints
import Langlands.Global.AdelicGroupLocalPoints
import Langlands.GroupScheme.Examples.SU3RootParametersQuadratic
import Mathlib.RingTheory.AdjoinRoot
import Mathlib.RingTheory.Norm.Basic
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.RingTheory.AlgebraTower

/-! # The field with involution of a conjugate-reciprocal polynomial -/

noncomputable section

universe u

open scoped TensorProduct
open Polynomial

namespace Langlands.CentralSimple.NormTorus

open Langlands.GroupScheme.Quaternionic Langlands.GroupScheme.SU3Root

variable {F E : Type u} [Field F] [Field E] [Algebra F E]

section Quadratic

variable [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]

/-- A polynomial over `E` is conjugate-reciprocal of degree `n` for `z` when
`g_{n-i} = (-1)ⁿ z ḡ_i` for `i ≤ n`. -/
def IsConjRecip (z : E) (n : ℕ) (g : E[X]) : Prop :=
  ∀ i ≤ n, g.coeff (n - i) = (-1) ^ n * z * conjugation F E (g.coeff i)

theorem conj_conj (e : E) : conjugation F E (conjugation F E e) = e :=
  conjugation_involutive F E e

theorem conj_neg_one_pow (n : ℕ) : conjugation F E ((-1) ^ n) = (-1) ^ n := by
  simp

section Field

variable {z : E} {n : ℕ} {g : E[X]}

theorem coeff_zero_eq_of_isConjRecip (hm : g.Monic) (hd : g.natDegree = n)
    (hg : IsConjRecip (F := F) z n g) : g.coeff 0 = (-1) ^ n * z := by
  have h := hg n le_rfl
  have hn : g.coeff n = 1 := hd ▸ hm.coeff_natDegree
  rw [Nat.sub_self, hn, map_one, mul_one] at h
  exact h

variable [hirr : Fact (Irreducible g)]

theorem root_ne_zero (hm : g.Monic) (hd : g.natDegree = n)
    (hg : IsConjRecip (F := F) z n g) (hz : z ≠ 0) : AdjoinRoot.root g ≠ 0 := by
  intro h0
  have h := AdjoinRoot.eval₂_root g
  rw [h0, eval₂_at_zero, coeff_zero_eq_of_isConjRecip hm hd hg] at h
  have : (-1 : E) ^ n * z = 0 := (AdjoinRoot.of g).injective (by rw [h, map_zero])
  exact hz ((mul_eq_zero.mp this).resolve_left (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)))

/-- The conjugate-reciprocal relation makes `X ↦ X⁻¹` compatible with conjugation. -/
theorem eval₂_root_inv (hm : g.Monic) (hd : g.natDegree = n)
    (hg : IsConjRecip (F := F) z n g) (hz : z ≠ 0) :
    g.eval₂ ((AdjoinRoot.of g).comp (conjugation F E : E →+* E)) (AdjoinRoot.root g)⁻¹ = 0 := by
  set t := AdjoinRoot.root g
  have ht : t ≠ 0 := root_ne_zero hm hd hg hz
  have hc : ((-1 : E) ^ n * z) ≠ 0 :=
    mul_ne_zero (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) hz
  have key : t ^ n * g.eval₂ ((AdjoinRoot.of g).comp (conjugation F E : E →+* E)) t⁻¹ =
      AdjoinRoot.of g ((-1) ^ n * z)⁻¹ * g.eval₂ (AdjoinRoot.of g) t := by
    rw [eval₂_eq_sum_range, eval₂_eq_sum_range, hd, Finset.mul_sum, Finset.mul_sum,
      ← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun k hk => ?_
    have hk' : k ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
    have hrel := hg (n - k) (Nat.sub_le n k)
    rw [Nat.sub_sub_self hk'] at hrel
    have hcoef : conjugation F E (g.coeff (n - k)) = ((-1) ^ n * z)⁻¹ * g.coeff k := by
      rw [hrel, ← mul_assoc, inv_mul_cancel₀ hc, one_mul]
    simp only [RingHom.coe_comp, Function.comp_apply, RingHom.coe_coe]
    rw [show n + 1 - 1 - k = n - k by omega, hcoef, map_mul, inv_pow]
    have hpow : t ^ n * (t ^ (n - k))⁻¹ = t ^ k := by
      have hsplit : t ^ n = t ^ k * t ^ (n - k) := by rw [← pow_add, Nat.add_sub_cancel' hk']
      rw [hsplit, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ ht), mul_one]
    calc t ^ n * (AdjoinRoot.of g ((-1) ^ n * z)⁻¹ * AdjoinRoot.of g (g.coeff k) *
          (t ^ (n - k))⁻¹)
        = AdjoinRoot.of g ((-1) ^ n * z)⁻¹ * AdjoinRoot.of g (g.coeff k) *
            (t ^ n * (t ^ (n - k))⁻¹) := by ring
      _ = _ := by rw [hpow]; ring
  have h0 : g.eval₂ (AdjoinRoot.of g) t = 0 := AdjoinRoot.eval₂_root g
  rw [h0, mul_zero] at key
  exact (mul_eq_zero.mp key).resolve_left (pow_ne_zero _ ht)

end Field

section Involution

variable {z : E} {n : ℕ} {g : E[X]} [Fact (Irreducible g)]
  (hm : g.Monic) (hd : g.natDegree = n) (hg : IsConjRecip (F := F) z n g) (hz : z ≠ 0)

/-- The ring endomorphism of `E[t]/(g)` acting by conjugation on `E` and sending `t` to
`t⁻¹`. -/
def conjRingHom : AdjoinRoot g →+* AdjoinRoot g :=
  AdjoinRoot.lift ((AdjoinRoot.of g).comp (conjugation F E : E →+* E)) (AdjoinRoot.root g)⁻¹
    (eval₂_root_inv hm hd hg hz)

include hm hd hg hz in
theorem conjRingHom_of (e : E) :
    conjRingHom hm hd hg hz (AdjoinRoot.of g e) = AdjoinRoot.of g (conjugation F E e) :=
  AdjoinRoot.lift_of _

include hm hd hg hz in
theorem conjRingHom_root :
    conjRingHom hm hd hg hz (AdjoinRoot.root g) = (AdjoinRoot.root g)⁻¹ :=
  AdjoinRoot.lift_root _

theorem conjRingHom_conjRingHom (p : AdjoinRoot g) :
    conjRingHom hm hd hg hz (conjRingHom hm hd hg hz p) = p := by
  have h : (conjRingHom hm hd hg hz).comp (conjRingHom hm hd hg hz) = RingHom.id _ := by
    refine AdjoinRoot.ringHom_ext (RingHom.ext fun e => ?_) ?_
    · simp only [RingHom.coe_comp, Function.comp_apply, conjRingHom_of, conj_conj,
        RingHom.id_apply]
    · simp only [RingHom.coe_comp, Function.comp_apply, conjRingHom_root, map_inv₀, inv_inv,
        RingHom.id_apply]
  exact congrArg (fun φ : AdjoinRoot g →+* AdjoinRoot g => φ p) h

/-- The `F`-algebra endomorphism underlying the involution. -/
def conjAlgHom : AdjoinRoot g →ₐ[F] AdjoinRoot g :=
  { conjRingHom hm hd hg hz with
    commutes' := fun a => by
      change conjRingHom hm hd hg hz (algebraMap F (AdjoinRoot g) a) = _
      rw [IsScalarTower.algebraMap_apply F E (AdjoinRoot g), AdjoinRoot.algebraMap_eq,
        conjRingHom_of, AlgEquiv.commutes] }

theorem conjAlgHom_apply (p : AdjoinRoot g) :
    conjAlgHom hm hd hg hz p = conjRingHom hm hd hg hz p := rfl

/-- The involution of `E[t]/(g)` acting by conjugation on `E` with `t ↦ t⁻¹`. -/
def involution : FirstKindInvolution F (AdjoinRoot g) where
  toLinearMap := (conjAlgHom hm hd hg hz).toLinearMap
  map_one' := map_one (conjAlgHom hm hd hg hz)
  map_mul' x y := by
    simp only [AlgHom.toLinearMap_apply, map_mul, mul_comm]
  involutive' x := conjRingHom_conjRingHom hm hd hg hz x

theorem involution_apply (p : AdjoinRoot g) :
    involution hm hd hg hz p = conjRingHom hm hd hg hz p := rfl

theorem involution_algebraMap (e : E) :
    involution hm hd hg hz (algebraMap E (AdjoinRoot g) e) =
      algebraMap E (AdjoinRoot g) (conjugation F E e) := by
  rw [involution_apply, AdjoinRoot.algebraMap_eq, conjRingHom_of]

theorem root_mul_involution_root :
    AdjoinRoot.root g * involution hm hd hg hz (AdjoinRoot.root g) = 1 := by
  rw [involution_apply, conjRingHom_root,
    mul_inv_cancel₀ (root_ne_zero hm hd hg hz)]

include hm hd hg in
theorem norm_root : Algebra.norm E (AdjoinRoot.root g) = z := by
  let pb := AdjoinRoot.powerBasis' hm
  have hgen : AdjoinRoot.root g = pb.gen := rfl
  have hmin : minpoly E pb.gen = g := by
    rw [← hgen, AdjoinRoot.minpoly_root hm.ne_zero, hm.leadingCoeff, inv_one, map_one, mul_one]
  rw [hgen, Algebra.PowerBasis.norm_gen_eq_coeff_zero_minpoly, hmin,
    coeff_zero_eq_of_isConjRecip hm hd hg]
  change (-1 : E) ^ g.natDegree * ((-1) ^ n * z) = z
  rw [hd, ← mul_assoc, ← pow_add, ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

include hm hd in
theorem finrank_adjoinRoot : Module.finrank E (AdjoinRoot g) = n := by
  rw [(AdjoinRoot.powerBasis' hm).finrank, ← hd]
  rfl

end Involution

end Quadratic

section Local

variable {B : Type u} [Ring B] [Algebra E B] [Algebra F B] [IsScalarTower F E B]
  (K : Type u) [CommRing K] [Algebra F K]

/-- The map `e ↦ 1 ⊗ e` from `E` to `K ⊗[F] B`. -/
abbrev incl : E →+* K ⊗[F] B :=
  ((Algebra.TensorProduct.includeRight : B →ₐ[F] K ⊗[F] B) : B →+* K ⊗[F] B).comp
    (algebraMap E B)

omit [Algebra F E] [IsScalarTower F E B] in
theorem incl_apply (e : E) : incl (B := B) K e = (1 : K) ⊗ₜ[F] algebraMap E B e := rfl

omit [Algebra F E] [IsScalarTower F E B] in
theorem incl_commute (e : E) (w : K ⊗[F] B) : Commute (incl K e) w := by
  induction w using TensorProduct.inductionOn with
  | tmul k b =>
    change (1 ⊗ₜ[F] algebraMap E B e) * (k ⊗ₜ[F] b) = (k ⊗ₜ[F] b) * (1 ⊗ₜ[F] algebraMap E B e)
    rw [Algebra.TensorProduct.tmul_mul_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul,
      mul_one, Algebra.commutes]
  | add w w' h h' => exact h.add_right h'

theorem incl_eq_map_comp :
    incl (B := B) K = ((Algebra.TensorProduct.map (AlgHom.id K K) (IsScalarTower.toAlgHom F E B) :
        K ⊗[F] E →+* K ⊗[F] B)).comp
      ((Algebra.TensorProduct.includeRight : E →ₐ[F] K ⊗[F] E) : E →+* K ⊗[F] E) := by
  ext e
  simp [incl_apply, Algebra.TensorProduct.map_tmul]

variable {K} {g : E[X]} (y : K ⊗[F] B) (hy : g.eval₂ (incl K) y = 0)

/-- Evaluation at `y` as a ring map from `E[t]/(g)`. -/
def rootHom : AdjoinRoot g →+* K ⊗[F] B :=
  Ideal.Quotient.lift _ (eval₂RingHom' (incl K) y (fun e => incl_commute K e y)) (by
    intro a ha
    obtain ⟨q, rfl⟩ := Ideal.mem_span_singleton.mp ha
    rw [map_mul]
    change g.eval₂ (incl K) y * _ = 0
    rw [hy, zero_mul])

omit [Algebra F E] [IsScalarTower F E B] in
theorem rootHom_of (e : E) : rootHom y hy (AdjoinRoot.of g e) = incl K e := by
  change rootHom y hy (AdjoinRoot.mk g (C e)) = _
  exact (Ideal.Quotient.lift_mk _ _ _).trans (eval₂_C _ _)

omit [Algebra F E] [IsScalarTower F E B] in
theorem rootHom_root : rootHom y hy (AdjoinRoot.root g) = y := by
  change rootHom y hy (AdjoinRoot.mk g X) = _
  exact (Ideal.Quotient.lift_mk _ _ _).trans (eval₂_X _ _)

/-- Evaluation at `y` as an `F`-algebra map. -/
def rootAlgHom : AdjoinRoot g →ₐ[F] K ⊗[F] B :=
  { rootHom y hy with
    commutes' := fun a => by
      change rootHom y hy (algebraMap F (AdjoinRoot g) a) = _
      rw [IsScalarTower.algebraMap_apply F E (AdjoinRoot g), AdjoinRoot.algebraMap_eq,
        rootHom_of, incl_apply, ← IsScalarTower.algebraMap_apply F E B]
      exact (Algebra.TensorProduct.includeRight : B →ₐ[F] K ⊗[F] B).commutes a }

theorem rootAlgHom_apply (p : AdjoinRoot g) : rootAlgHom y hy p = rootHom y hy p := rfl

/-- The `K`-algebra map `K ⊗[F] E[t]/(g) → K ⊗[F] B` sending `t` to `y`. -/
def embedding : K ⊗[F] AdjoinRoot g →ₐ[K] K ⊗[F] B :=
  Algebra.TensorProduct.lift (Algebra.ofId K (K ⊗[F] B)) (rootAlgHom y hy)
    (fun k p => by
      simpa only [Algebra.ofId_apply] using Algebra.commute_algebraMap_left k (rootAlgHom y hy p))

theorem embedding_tmul (k : K) (p : AdjoinRoot g) :
    embedding y hy (k ⊗ₜ[F] p) = algebraMap K (K ⊗[F] B) k * rootHom y hy p := by
  rw [embedding, Algebra.TensorProduct.lift_tmul]
  rfl

theorem embedding_one_tmul_algebraMap (e : E) :
    embedding y hy ((1 : K) ⊗ₜ[F] algebraMap E (AdjoinRoot g) e) =
      (1 : K) ⊗ₜ[F] algebraMap E B e := by
  rw [embedding_tmul, map_one, one_mul, AdjoinRoot.algebraMap_eq, rootHom_of, incl_apply]

theorem embedding_one_tmul (p : AdjoinRoot g) :
    embedding y hy ((1 : K) ⊗ₜ[F] p) = rootHom y hy p := by
  rw [embedding_tmul, map_one, one_mul]

/-- If `1, y, …, y^{n-1}` are independent over `K ⊗[F] E`, the embedding is injective. -/
theorem embedding_injective (hm : g.Monic) (b : Module.Basis (Fin 2) F E)
    (hind : ∀ c : Fin g.natDegree → K ⊗[F] E,
      ∑ i, Algebra.TensorProduct.map (AlgHom.id K K) (IsScalarTower.toAlgHom F E B) (c i) *
        y ^ (i : ℕ) = 0 → c = 0) :
    Function.Injective (embedding y hy) := by
  classical
  rw [injective_iff_map_eq_zero]
  intro u hu
  let pb := AdjoinRoot.powerBasis' hm
  let bP : Module.Basis (Fin 2 × Fin g.natDegree) F (AdjoinRoot g) := b.smulTower pb.basis
  let bK := Algebra.TensorProduct.basis K bP
  let r := bK.repr u
  let c : Fin g.natDegree → K ⊗[F] E := fun i => ∑ j, r (j, i) • ((1 : K) ⊗ₜ[F] b j)
  have hbK (j : Fin 2) (i : Fin g.natDegree) :
      embedding y hy (bK (j, i)) = incl K (b j) * y ^ (i : ℕ) := by
    rw [Algebra.TensorProduct.basis_apply, embedding_one_tmul,
      show bP (j, i) = b j • pb.basis i from Module.Basis.smulTower_apply _ _ _,
      Algebra.smul_def, map_mul, AdjoinRoot.algebraMap_eq, rootHom_of]
    congr 1
    have hb : pb.basis i = AdjoinRoot.root g ^ (i : ℕ) := pb.basis_eq_pow i
    rw [hb, map_pow, rootHom_root]
  have hsum : ∑ i, Algebra.TensorProduct.map (AlgHom.id K K) (IsScalarTower.toAlgHom F E B)
      (c i) * y ^ (i : ℕ) = embedding y hy u := by
    conv_rhs => rw [← bK.sum_repr u]
    rw [map_sum, Fintype.sum_prod_type, Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, map_smul, hbK, smul_mul_assoc, Algebra.TensorProduct.map_tmul]
    rfl
  have hc : c = 0 := hind c (hsum.trans hu)
  have hr : r = 0 := by
    ext ⟨j, i⟩
    have hci : ∑ j, r (j, i) • Algebra.TensorProduct.basis K b j = 0 := by
      simpa [c, Algebra.TensorProduct.basis_apply] using congrFun hc i
    have hli := (Algebra.TensorProduct.basis K b).linearIndependent
    exact Fintype.linearIndependent_iff.mp hli (fun j => r (j, i)) hci j
  rw [← bK.sum_repr u]
  change ∑ ij, r ij • bK ij = 0
  simp [hr]

end Local

section LocalInvolution

variable [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]
  {B : Type u} [Ring B] [Algebra E B] [Algebra F B] [IsScalarTower F E B]
  {K : Type u} [CommRing K] [Algebra F K]
  {z : E} {n : ℕ} {g : E[X]} [Fact (Irreducible g)]
  (hm : g.Monic) (hd : g.natDegree = n) (hg : IsConjRecip (F := F) z n g) (hz : z ≠ 0)
  (τ : FirstKindInvolution F B)
  (hτ : ∀ e : E, τ (algebraMap E B e) = algebraMap E B (conjugation F E e))
  (y : K ⊗[F] B) (hy : g.eval₂ (incl K) y = 0) (hyτ : y * τ.baseChange K y = 1)

omit [IsScalarTower F E B] in
include hτ hyτ in
theorem rootHom_involution (p : AdjoinRoot g) :
    rootHom y hy (involution hm hd hg hz p) = τ.baseChange K (rootHom y hy p) := by
  let κ : AdjoinRoot g →+* K ⊗[F] B :=
    { toFun := fun p => τ.baseChange K (rootHom y hy p)
      map_one' := by simp only [map_one, FirstKindInvolution.map_one]
      map_mul' := fun p q => by
        show τ.baseChange K (rootHom y hy (p * q)) =
          τ.baseChange K (rootHom y hy p) * τ.baseChange K (rootHom y hy q)
        rw [mul_comm p q, map_mul, FirstKindInvolution.map_mul]
      map_zero' := by simp only [map_zero]
      map_add' := fun p q => by simp only [map_add] }
  have h : (rootHom y hy).comp (conjRingHom hm hd hg hz) = κ := by
    refine AdjoinRoot.ringHom_ext (RingHom.ext fun e => ?_) ?_
    · simp only [RingHom.coe_comp, Function.comp_apply, conjRingHom_of, rootHom_of, incl_apply,
        κ, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, FirstKindInvolution.baseChange_tmul,
        hτ]
    · simp only [RingHom.coe_comp, Function.comp_apply, conjRingHom_root, κ, RingHom.coe_mk,
        MonoidHom.coe_mk, OneHom.coe_mk, rootHom_root]
      have hw : rootHom y hy (AdjoinRoot.root g)⁻¹ * y = 1 := by
        have h1 : rootHom y hy ((AdjoinRoot.root g)⁻¹ * AdjoinRoot.root g) = 1 := by
          rw [inv_mul_cancel₀ (root_ne_zero hm hd hg hz), map_one]
        rwa [map_mul, rootHom_root] at h1
      calc rootHom y hy (AdjoinRoot.root g)⁻¹
          = rootHom y hy (AdjoinRoot.root g)⁻¹ * (y * τ.baseChange K y) := by rw [hyτ, mul_one]
        _ = τ.baseChange K y := by rw [← mul_assoc, hw, one_mul]
  exact congrArg (fun φ : AdjoinRoot g →+* K ⊗[F] B => φ p) h

include hτ hyτ in
theorem embedding_involution (u : K ⊗[F] AdjoinRoot g) :
    embedding y hy ((involution hm hd hg hz).baseChange K u) =
      τ.baseChange K (embedding y hy u) := by
  induction u using TensorProduct.inductionOn with
  | tmul k p =>
    rw [FirstKindInvolution.baseChange_tmul, embedding_tmul, embedding_tmul,
      rootHom_involution hm hd hg hz τ hτ y hy hyτ, ← Algebra.smul_def, ← Algebra.smul_def,
      FirstKindInvolution.map_smul]
  | add u u' h h' => rw [FirstKindInvolution.map_add, map_add, map_add, h, h',
      FirstKindInvolution.map_add]

end LocalInvolution

end Langlands.CentralSimple.NormTorus
