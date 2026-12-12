import Langlands.Shimura.Coefficients.SimilitudeSemistableFrobeniusWeight
import Mathlib.RingTheory.SimpleModule.Basic

/-! # Opposite square-zero directions from a Frobenius eigenspace map -/

noncomputable section

open Module.End Polynomial
open scoped Classical TensorProduct

namespace Langlands.Shimura.AlgebraInvolution

variable {K A : Type} [Field K] [Algebra K ℂ] [Ring A] [Algebra K A]
  {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {σ : AlgebraInvolution K A}

local notation "B" => ℂ ⊗[K] A

/-- In the given realization, `X` identifies the `d`-eigenspace with the
`a`-eigenspace and annihilates the other eigenspaces. -/
def IsEigenspaceMonodromy (φ : B →ₐ[ℂ] Module.End ℂ V) (T : Module.End ℂ V)
    (X : B) (a d : ℂ) : Prop :=
  Set.BijOn (φ X) (T.eigenspace d : Set V) (T.eigenspace a : Set V) ∧
    ∀ t ≠ d, T.eigenspace t ≤ LinearMap.ker (φ X)

private theorem ext_on_eigenspaces {T R S : Module.End ℂ V} (hs : T.IsSemisimple)
    (h : ∀ t x, x ∈ T.eigenspace t → R x = S x) : R = S := by
  apply sub_eq_zero.mp
  apply LinearMap.ker_eq_top.mp
  rw [eq_top_iff, ← hs.iSup_eigenspace_eq_top, iSup_le_iff]
  exact fun t x hx => LinearMap.mem_ker.mpr (sub_eq_zero.mpr (h t x hx))

private theorem involution_aeval (τ : AlgebraInvolution ℂ B) (b : B) (p : ℂ[X]) :
    τ (aeval b p) = aeval (τ b) p := by
  have hpow (n : ℕ) : τ (b ^ n) = τ b ^ n := by
    induction n with
    | zero => simp
    | succ n ih => rw [pow_succ, τ.apply_mul, ih, pow_succ']
  induction p using Polynomial.induction_on' with
  | add p r hp hr => simp [hp, hr]
  | monomial n t =>
    simp only [aeval_monomial, τ.apply_mul, τ.apply_algebraMap, hpow]
    exact (Algebra.commutes t _).symm

set_option maxHeartbeats 800000 in
private theorem exists_paired_projector (φ : B →ₐ[ℂ] Module.End ℂ V)
    (g : σ.Points ℂ) {a d : ℂ} (ha : a ≠ 0)
    (hm : (Points.multiplier σ ℂ g : ℂ) = a * d) :
    let T := φ (g.val.1 : B)
    ∃ P : B, (∀ t x, x ∈ T.eigenspace t → φ P x = if t = a then x else 0) ∧
      (∀ t x, x ∈ T.eigenspace t →
        φ (σ.baseChange ℂ P) x = if t = d then x else 0) := by
  let τ := σ.baseChange ℂ
  let u := τ.underlyingUnit g
  let m := Points.multiplier σ ℂ g
  let T := φ (u : B)
  let U := φ (↑u⁻¹ : B)
  dsimp only
  have hleft (x : V) : U (T x) = x := by
    change (φ (↑u⁻¹ : B) * φ (u : B)) x = x
    rw [← _root_.map_mul, Units.inv_mul, _root_.map_one, Module.End.one_apply]
  have hτ : τ (u : B) = algebraMap ℂ B (m : ℂ) * (↑u⁻¹ : B) := by
    have h := (τ.mem_similitudes_iff g.val).mp g.property
    change (u : B) * τ (u : B) = algebraMap ℂ B (m : ℂ) at h
    calc
      τ (u : B) = (↑u⁻¹ : B) * ((u : B) * τ (u : B)) := by
        rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = algebraMap ℂ B (m : ℂ) * (↑u⁻¹ : B) := by
        rw [h]
        exact (Algebra.commutes (m : ℂ) (↑u⁻¹ : B)).symm
  let eigenvalues := Finset.univ.image (Eigenvalues.val T)
  let nodes := eigenvalues ∪ eigenvalues.image (fun t => (m : ℂ) * t⁻¹)
  let p := Lagrange.interpolate nodes id (fun t => if t = a then (1 : ℂ) else 0)
  have hp {t : ℂ} (ht : t ∈ nodes) : p.eval t = if t = a then 1 else 0 :=
    Lagrange.eval_interpolate_at_node (v := id) (fun t => if t = a then 1 else 0)
      Function.injective_id.injOn ht
  refine ⟨aeval (u : B) p, ?_⟩
  have he (t : ℂ) (ht : T.HasEigenvalue t) : t ∈ eigenvalues := by
    change t ∈ Finset.univ.image (Eigenvalues.val T)
    exact Finset.mem_image.mpr ⟨(⟨t, ht⟩ : T.Eigenvalues), Finset.mem_univ _, rfl⟩
  have hzero (t : ℂ) (ht : ¬ T.HasEigenvalue t) (x : V) (hx : x ∈ T.eigenspace t) :
      x = 0 := by
    have hbot : T.eigenspace t = ⊥ := not_ne_iff.mp (mt hasEigenvalue_iff.mpr ht)
    rw [hbot] at hx
    simpa using hx
  constructor
  · intro t x hx
    change x ∈ T.eigenspace t at hx
    by_cases ht : T.HasEigenvalue t
    · rw [← aeval_algHom_apply φ, aeval_apply_of_mem_apply_eq_smul (mem_eigenspace_iff.mp hx),
        hp (Finset.mem_union_left _ (he t ht))]
      split_ifs <;> simp
    · simp [hzero t ht x hx]
  · intro t x hx
    change x ∈ T.eigenspace t at hx
    by_cases ht : T.HasEigenvalue t
    · have ht0 : t ≠ 0 := by
        intro hz
        obtain ⟨y, hy, hy0⟩ := ht.exists_hasEigenvector
        have hTy := mem_eigenspace_iff.mp hy
        rw [hz, zero_smul] at hTy
        exact hy0 (by rw [← hleft y, hTy, map_zero])
      have hUx : U x = t⁻¹ • x := by
        have h := hleft x
        rw [mem_eigenspace_iff.mp hx, LinearMap.map_smul] at h
        calc
          U x = t⁻¹ • (t • U x) := by rw [smul_smul, inv_mul_cancel₀ ht0, one_smul]
          _ = t⁻¹ • x := congrArg (t⁻¹ • ·) h
      have hτx : φ (τ (u : B)) x = ((m : ℂ) * t⁻¹) • x := by
        rw [hτ, _root_.map_mul, φ.commutes, mul_apply, Module.algebraMap_end_apply, hUx, smul_smul]
      have hnode : (m : ℂ) * t⁻¹ ∈ nodes :=
        Finset.mem_union_right _ (Finset.mem_image.mpr ⟨t, he t ht, rfl⟩)
      have hrecip : (m : ℂ) * t⁻¹ = a ↔ t = d := by
        change (m : ℂ) = a * d at hm
        rw [mul_inv_eq_iff_eq_mul₀ ht0, hm, mul_right_inj' ha, eq_comm]
      rw [involution_aeval, ← aeval_algHom_apply φ, aeval_apply_of_mem_apply_eq_smul hτx, hp hnode]
      simp [hrecip]
    · simp [hzero t ht x hx]

private theorem exists_inner_inverse {R : Type*} [Ring R] [IsSemisimpleRing R] (x : R) :
    ∃ y : R, x * y * x = x := by
  let f := LinearMap.toSpanSingleton R R x
  obtain ⟨S, hS⟩ := exists_isCompl (LinearMap.range f)
  let p := (LinearMap.range f).projection S hS
  obtain ⟨y, hy⟩ := (LinearMap.mem_range (f := f)).mp
    (Submodule.projection_apply_mem hS (1 : R))
  change y * x = p 1 at hy
  have hx : x ∈ LinearMap.range f := ⟨1, LinearMap.toSpanSingleton_apply_one R R x⟩
  use y
  calc
    x * y * x = x • p 1 := by rw [← hy, mul_assoc]; rfl
    _ = p (x • 1) := (p.map_smul x 1).symm
    _ = x := by
      change p (x * 1) = x
      rw [mul_one]
      exact Submodule.projection_apply_of_mem_left hS hx

set_option maxHeartbeats 1000000 in
/-- An anti-invariant eigenspace isomorphism in a semisimple algebra has an
opposite square-zero direction. The two idempotents are the projectors onto
the target and source eigenspaces. -/
theorem exists_squareZeroPair_of_isEigenspaceMonodromy [IsSemisimpleRing B]
    (φ : B →ₐ[ℂ] Module.End ℂ V) (hφ : Function.Injective φ)
    (g : σ.Points ℂ) {a d : ℂ} (ha : a ≠ 0) (had : a ≠ d)
    (hm : (Points.multiplier σ ℂ g : ℂ) = a * d)
    (hs : (φ (g.val.1 : B)).IsSemisimple)
    (X : B) (hX : σ.baseChange ℂ X = -X)
    (hN : IsEigenspaceMonodromy φ (φ (g.val.1 : B)) X a d) :
    ∃ b : SquareZeroPair (S := ℂ) σ,
      b.upper = X ∧ b.HasEigenspaceProjections φ (φ (g.val.1 : B)) a d := by
  let τ := σ.baseChange ℂ
  let T := φ (g.val.1 : B)
  obtain ⟨P, hP, hQ⟩ := exists_paired_projector φ g ha hm
  let Q := τ P
  have hQQstar : τ Q = P := τ.apply_apply P
  have hext {R S : B} (h : ∀ t x, x ∈ T.eigenspace t → φ R x = φ S x) :
      R = S := hφ (ext_on_eigenspaces hs h)
  have hid (R : B) (e : ℂ)
      (hR : ∀ t x, x ∈ T.eigenspace t → φ R x = if t = e then x else 0) : R * R = R := by
    apply hext
    intro t x hx
    rw [_root_.map_mul, mul_apply]
    by_cases ht : t = e
    · have hRx : φ R x = x := by simpa [ht] using hR t x hx
      simp only [hRx]
    · have hRx : φ R x = 0 := by simpa [ht] using hR t x hx
      simp only [hRx, map_zero]
  have hPP : P * P = P := hid P a hP
  have hQQ : Q * Q = Q := hid Q d hQ
  have hPQ : P * Q = 0 := by
    apply hext
    intro t x hx
    rw [_root_.map_mul, mul_apply, hQ t x hx, map_zero, LinearMap.zero_apply]
    split_ifs with h
    · subst t
      simp [hP d x hx, Ne.symm had]
    · exact map_zero (φ P)
  have hQmem (x : V) : φ Q x ∈ T.eigenspace d := by
    have h : T * φ Q = d • φ Q := by
      apply ext_on_eigenspaces hs
      intro t y hy
      rw [mul_apply, LinearMap.smul_apply, hQ t y hy]
      split_ifs with ht
      · subst t
        exact mem_eigenspace_iff.mp hy
      · simp
    exact mem_eigenspace_iff.mpr (DFunLike.congr_fun h x)
  have hPX : P * X = X := by
    apply hext
    intro t x hx
    rw [_root_.map_mul, mul_apply]
    by_cases ht : t = d
    · subst t
      simpa using hP a (φ X x) (hN.1.mapsTo hx)
    · simp [LinearMap.mem_ker.mp (hN.2 t ht hx)]
  have hXQ : X * Q = X := by
    apply hext
    intro t x hx
    rw [_root_.map_mul, mul_apply, hQ t x hx]
    split_ifs with ht
    · rfl
    · simp [LinearMap.mem_ker.mp (hN.2 t ht hx)]
  have hXX : X * X = 0 := by
    apply hext
    intro t x hx
    rw [_root_.map_mul, mul_apply, map_zero, LinearMap.zero_apply]
    by_cases ht : t = d
    · subst t
      exact LinearMap.mem_ker.mp (hN.2 a had (hN.1.mapsTo hx))
    · simp [LinearMap.mem_ker.mp (hN.2 t ht hx)]
  obtain ⟨Z, hZ⟩ := exists_inner_inverse X
  let Y := Q * Z * P
  have hQY : Q * Y = Y := calc
    Q * Y = Q * Q * Z * P := by simp only [Y, mul_assoc]
    _ = Y := by rw [hQQ]
  have hYP : Y * P = Y := calc
    Y * P = Q * Z * (P * P) := by simp only [Y, mul_assoc]
    _ = Y := by rw [hPP]
  have hXYX : X * Y * X = X := calc
    X * Y * X = (X * Q) * Z * (P * X) := by simp only [Y, mul_assoc]
    _ = X := by rw [hXQ, hPX, hZ]
  have hXY : X * Y = P := by
    apply hext
    intro t x hx
    have hval : φ P x = if t = a then x else 0 := hP t x hx
    by_cases ht : t = a
    · subst t
      obtain ⟨v, _, hV⟩ := hN.1.surjOn hx
      rw [hval, ite_eq_left rfl, ← hV]
      simpa only [_root_.map_mul, mul_apply] using DFunLike.congr_fun (congrArg φ hXYX) v
    · simp [Y, _root_.map_mul, mul_apply, hval, ht]
  have hYX : Y * X = Q := by
    apply hext
    intro t x hx
    rw [_root_.map_mul, mul_apply, hQ t x hx]
    split_ifs with ht
    · subst t
      refine hN.1.injOn ?_ hx ?_
      · change φ Y (φ X x) ∈ T.eigenspace d
        simpa only [Y, _root_.map_mul, mul_apply] using
          hQmem (φ Z (φ P (φ X x)))
      · simpa only [_root_.map_mul, mul_apply] using DFunLike.congr_fun (congrArg φ hXYX) x
    · simp [LinearMap.mem_ker.mp (hN.2 t ht hx)]
  have hYneg : (-τ Y) * X = Q := by
    have h := congrArg τ hXY
    rwa [τ.apply_mul, hX, mul_neg, ← neg_mul] at h
  have hYstar : τ Y = -Y := by
    have hfix : (-τ Y) * P = -τ Y := by
      have h := congrArg τ hQY
      rw [τ.apply_mul, hQQstar] at h
      rw [neg_mul, h]
    have hneg : -τ Y = Y := calc
      -τ Y = (-τ Y) * P := hfix.symm
      _ = (-τ Y) * (X * Y) := by rw [hXY]
      _ = Q * Y := by rw [← mul_assoc, hYneg]
      _ = Y := hQY
    simpa only [neg_neg] using congrArg Neg.neg hneg
  have hYY : Y * Y = 0 := calc
    Y * Y = (Y * P) * (Q * Y) := by rw [hYP, hQY]
    _ = Y * (P * Q) * Y := by simp only [mul_assoc]
    _ = 0 := by rw [hPQ, mul_zero, zero_mul]
  let b : SquareZeroPair (S := ℂ) σ :=
    ⟨X, Y, hX, hYstar, hXX, hYY, hXYX, by rw [hYX, hQY]⟩
  refine ⟨b, rfl, ?_⟩
  change (∀ t x, x ∈ T.eigenspace t → φ (X * Y) x = if t = a then x else 0) ∧
    (∀ t x, x ∈ T.eigenspace t → φ (Y * X) x = if t = d then x else 0)
  rw [hXY, hYX]
  exact ⟨hP, hQ⟩

end Langlands.Shimura.AlgebraInvolution
