import Langlands.Shimura.Unitary.KottwitzSatakeRegularTorus
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.RingTheory.Nilpotent.Basic

/-! # The unipotent commutator at a regular diagonal point -/

noncomputable section

open NumberField
open scoped Classical TensorProduct

set_option autoImplicit false
set_option linter.unusedSectionVars false
set_option maxHeartbeats 1000000

universe u v w uS

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
variable {S : Type uS} [Field S] [Algebra ℚ S]
variable (C : GeometricChart c θ) (e : S →ₐ[ℚ] PadicAlgCl p)

local notation "R" => S ⊗[ℚ] A
local notation "G" => σ.rationalInvolution.Points S
local notation "starS" => σ.rationalInvolution.baseChange S

/-- Tensors whose geometric matrices vanish below the specified superdiagonal.
At degree zero they are upper triangular and at degree one they are strictly upper triangular. -/
def upperTensorFiltration (d : ℕ) : Submodule S R where
  carrier := {x | ∀ i (k l : Fin n), l.val < k.val + d → C.coordinatesOver e x i k l = 0}
  zero_mem' := by simp
  add_mem' {x y} hx hy := fun i k l h => by
    rw [map_add, Pi.add_apply, Matrix.add_apply, hx i k l h, hy i k l h, zero_add]
  smul_mem' a x hx := fun i k l h => by
    rw [C.coordinatesOver_smul, Pi.smul_apply, Matrix.smul_apply, hx i k l h, smul_zero]

theorem mul_mem_upperTensorFiltration {a b : ℕ} {x y : R}
    (hx : x ∈ upperTensorFiltration C e a) (hy : y ∈ upperTensorFiltration C e b) :
    x * y ∈ upperTensorFiltration C e (a + b) := by
  intro i k l h
  rw [map_mul, Pi.mul_apply, Matrix.mul_apply]
  refine Finset.sum_eq_zero fun j _ => ?_
  by_cases hj : j.val < k.val + a
  · rw [hx i k j hj, zero_mul]
  · rw [hy i j l (by omega), mul_zero]

private theorem mem_upperTensorFiltration_zero_iff {x : R} :
    x ∈ upperTensorFiltration C e 0 ↔
      ∀ i, (C.coordinatesOver e x i).IsUpperTriangular := by
  change (∀ i (k l : Fin n), l.val < k.val + 0 → C.coordinatesOver e x i k l = 0) ↔ _
  simp only [add_zero]
  rfl

private theorem one_add_isUnit {x : R} (hx : x ∈ upperTensorFiltration C e 1) :
    IsUnit (1 + x) := by
  apply IsNilpotent.isUnit_one_add
  have hpow (d : ℕ) : x ^ d ∈ upperTensorFiltration C e d := by
    induction d with
    | zero =>
      rw [pow_zero]
      exact (mem_upperTensorFiltration_zero_iff C e).mpr fun i => by
        simpa only [map_one, Pi.one_apply] using
          (Matrix.blockTriangular_one : (1 : Matrix (Fin n) (Fin n) (PadicAlgCl p)).IsUpperTriangular)
    | succ d hd =>
      rw [pow_succ]
      exact mul_mem_upperTensorFiltration C e hd hx
  refine ⟨n, C.coordinatesOver_injective e ?_⟩
  rw [map_zero]
  funext i
  ext k l
  exact hpow n i k l (by have := l.isLt; omega)

private def tensorMatrixUnit (i : K →+* ℂ) : Rˣ →*
    Langlands.GeneralLinear n (PadicAlgCl p) :=
  Units.map ((Pi.evalRingHom _ i).comp (C.coordinatesOver e)).toMonoidHom

private def unitriangularTensorGroup : Subgroup Rˣ :=
  ⨅ i : K →+* ℂ, (GeneralLinear.upperUnipotent n (PadicAlgCl p)).comap (tensorMatrixUnit C e i)

private theorem mem_unitriangularTensorGroup_iff {x : Rˣ} :
    x ∈ unitriangularTensorGroup C e ↔
      ∀ i, (C.coordinatesOver e (x : R) i).IsUpperTriangular ∧
        ∀ k, C.coordinatesOver e (x : R) i k k = 1 := by
  rw [unitriangularTensorGroup, Subgroup.mem_iInf]
  rfl

private theorem val_sub_one_mem_iff {x : Rˣ} :
    (x : R) - 1 ∈ upperTensorFiltration C e 1 ↔ x ∈ unitriangularTensorGroup C e := by
  rw [mem_unitriangularTensorGroup_iff]
  change (∀ i (k l : Fin n), l.val < k.val + 1 → C.coordinatesOver e ((x : R) - 1) i k l = 0) ↔ _
  simp only [map_sub, map_one, Pi.sub_apply, Pi.one_apply, Matrix.sub_apply, sub_eq_zero]
  constructor
  · intro hx i
    exact ⟨fun k l h => (hx i k l (by change l.val < k.val at h; omega)).trans
      (Matrix.one_apply_ne h.ne'), fun k => (hx i k k (by omega)).trans (Matrix.one_apply_eq k)⟩
  · intro hx i k l h
    rcases eq_or_lt_of_le (show l ≤ k from by change l.val ≤ k.val; omega) with he | hl
    · subst l
      rw [(hx i).2, Matrix.one_apply_eq]
    · rw [(hx i).1 hl, Matrix.one_apply_ne hl.ne']

private theorem inverseUnits_mem_unitriangularTensorGroup (hn : 0 < n) {x : Rˣ}
    (hx : x ∈ unitriangularTensorGroup C e) :
    (starS).inverseUnits x ∈ unitriangularTensorGroup C e := by
  have hxinv := (mem_unitriangularTensorGroup_iff C e).mp
    (Subgroup.inv_mem (unitriangularTensorGroup C e) hx)
  rw [mem_unitriangularTensorGroup_iff]
  intro i
  constructor
  · intro k l h
    change C.coordinatesOver e (starS (↑x⁻¹ : R)) i k l = 0
    rw [C.coordinatesOver_involution e hn]
    exact (hxinv _).1 (Fin.rev_lt_rev.mpr h)
  · intro k
    change C.coordinatesOver e (starS (↑x⁻¹ : R)) i k k = 1
    rw [C.coordinatesOver_involution e hn]
    exact (hxinv _).2 _

/-- The upper unipotent subgroup of the chart over the chosen coefficient field. -/
def upperUnipotentGroup : Subgroup G :=
  (unitriangularTensorGroup C e).comap pointTensorUnit ⊓
    (AlgebraInvolution.Points.multiplier σ.rationalInvolution S).ker

theorem mem_upperUnipotentGroup_iff {g : G} :
    g ∈ upperUnipotentGroup C e ↔ IsUpperUnipotent C e g := by
  rw [upperUnipotentGroup, Subgroup.mem_inf, Subgroup.mem_comap,
    MonoidHom.mem_ker, mem_unitriangularTensorGroup_iff]
  exact ⟨fun ⟨h, hm⟩ => ⟨hm, fun i => (h i).2, fun i _ _ hk => (h i).1 hk⟩,
    fun ⟨hm, hd, hl⟩ => ⟨fun i => ⟨fun _ _ h => hl i _ _ h, hd i⟩, hm⟩⟩

private theorem diagonal_mul_unitriangular {T Y : R} {d : (K →+* ℂ) → Fin n → PadicAlgCl p}
    (hT : ∀ i, C.coordinatesOver e T i = Matrix.diagonal (d i))
    (hY : ∀ i, (C.coordinatesOver e Y i).IsUpperTriangular ∧
      ∀ k, C.coordinatesOver e Y i k k = 1) :
    ∀ i, (C.coordinatesOver e (T * Y) i).IsUpperTriangular ∧
      ∀ k, C.coordinatesOver e (T * Y) i k k = d i k := by
  intro i
  rw [map_mul, Pi.mul_apply, hT i]
  exact ⟨fun k l h => by rw [Matrix.diagonal_mul, (hY i).1 h, mul_zero],
    fun k => by rw [Matrix.diagonal_mul, (hY i).2, mul_one]⟩

private theorem diagonal_intertwiner_eq_zero
    {T Y x : R} {d : (K →+* ℂ) → Fin n → PadicAlgCl p}
    (hT : ∀ i, C.coordinatesOver e T i = Matrix.diagonal (d i))
    (hinj : ∀ i, Function.Injective (d i))
    (hY : ∀ i, (C.coordinatesOver e Y i).IsUpperTriangular ∧
      ∀ k, C.coordinatesOver e Y i k k = 1)
    (hx : x ∈ upperTensorFiltration C e 1) (he : T * x = x * (T * Y)) : x = 0 := by
  apply C.coordinatesOver_injective e
  rw [map_zero]
  funext i
  ext k l
  change C.coordinatesOver e x i k l = 0
  induction l using WellFoundedLT.induction with
  | ind l ih =>
    by_cases h : l ≤ k
    · exact hx i k l (by change l.val ≤ k.val at h; omega)
    let M := C.coordinatesOver e (T * Y) i
    have hM : M.IsUpperTriangular ∧ ∀ j, M j j = d i j :=
      diagonal_mul_unitriangular C e hT hY i
    have hmul : (C.coordinatesOver e x i * M) k l = C.coordinatesOver e x i k l * d i l := by
      rw [Matrix.mul_apply, Fintype.sum_eq_single l]
      · rw [hM.2]
      · intro j hj
        rcases lt_or_gt_of_ne hj with hj | hj
        · rw [ih j hj, zero_mul]
        · rw [hM.1 hj, mul_zero]
    have hekl := congrArg (fun z : R => C.coordinatesOver e z i k l) he
    simp only [map_mul (C.coordinatesOver e), Pi.mul_apply, hT, Matrix.diagonal_mul] at hekl
    have hM' : M = Matrix.diagonal (d i) * C.coordinatesOver e Y i := by
      dsimp only [M]
      rw [map_mul, Pi.mul_apply, hT i]
    rw [← hM'] at hekl
    rw [hmul, mul_comm (C.coordinatesOver e x i k l)] at hekl
    by_contra hxne
    exact h (le_of_eq ((hinj i) (mul_right_cancel₀ hxne hekl)).symm)

variable [Module.Finite ℚ A]

private theorem existsUnique_unitriangular_intertwiner
    {T Y : Rˣ} {d : (K →+* ℂ) → Fin n → PadicAlgCl p}
    (hT : ∀ i, C.coordinatesOver e (T : R) i = Matrix.diagonal (d i))
    (hinj : ∀ i, Function.Injective (d i))
    (hY : Y ∈ unitriangularTensorGroup C e) :
    ∃! U : unitriangularTensorGroup C e, T * (U : Rˣ) = (U : Rˣ) * (T * Y) := by
  let V := upperTensorFiltration C e 1
  let Q : R := (T * Y : Rˣ)
  have hY' := (mem_unitriangularTensorGroup_iff C e).mp hY
  have hQ : ∀ i, (C.coordinatesOver e Q i).IsUpperTriangular ∧
      ∀ k, C.coordinatesOver e Q i k k = d i k :=
    diagonal_mul_unitriangular C e hT hY'
  have hT₀ : (T : R) ∈ upperTensorFiltration C e 0 :=
    (mem_upperTensorFiltration_zero_iff C e).mpr fun i k l hl => by
      change l < k at hl
      rw [hT i, Matrix.diagonal_apply_ne _ hl.ne']
  have hQ₀ : Q ∈ upperTensorFiltration C e 0 :=
    (mem_upperTensorFiltration_zero_iff C e).mpr fun i => (hQ i).1
  have hQsub : Q - (T : R) ∈ V := by
    intro i k l hkl
    have hle : l ≤ k := by change l.val ≤ k.val; omega
    rcases eq_or_lt_of_le hle with he | hl
    · subst l
      rw [map_sub, Pi.sub_apply, Matrix.sub_apply, (hQ i).2, hT, Matrix.diagonal_apply_eq, sub_self]
    · rw [map_sub, Pi.sub_apply, Matrix.sub_apply, (hQ i).1 hl,
        hT, Matrix.diagonal_apply_ne _ hl.ne', sub_self]
  let L : V →ₗ[S] V :=
    ((LinearMap.mulLeft S (T : R)) - LinearMap.mulRight S Q).restrict fun z hz =>
      V.sub_mem (mul_mem_upperTensorFiltration C e hT₀ hz)
        (mul_mem_upperTensorFiltration C e hz hQ₀)
  have hL (z : V) : (L z : R) = (T : R) * (z : R) - (z : R) * Q := rfl
  have hLinj : Function.Injective L := by
    apply (LinearMap.ker_eq_bot).mp
    rw [LinearMap.ker_eq_bot']
    intro z hz
    apply Subtype.ext
    have he : (L z : R) = 0 := congrArg Subtype.val hz
    rw [hL, sub_eq_zero] at he
    exact diagonal_intertwiner_eq_zero C e hT hinj hY' z.2 he
  obtain ⟨z, hz⟩ := LinearMap.surjective_of_injective hLinj ⟨_, hQsub⟩
  obtain ⟨U, hU⟩ := one_add_isUnit C e z.2
  have hUz : (U : R) - 1 = (z : R) := by rw [hU, add_sub_cancel_left]
  have hcond (x : unitriangularTensorGroup C e) :
      T * (x : Rˣ) = (x : Rˣ) * (T * Y) ↔
        L ⟨(x : Rˣ).val - 1, (val_sub_one_mem_iff C e).mpr x.2⟩ = ⟨_, hQsub⟩ := by
    rw [Units.ext_iff, Subtype.ext_iff, hL]
    change (T : R) * (x : Rˣ).val = (x : Rˣ).val * Q ↔
      (T : R) * ((x : Rˣ).val - 1) - ((x : Rˣ).val - 1) * Q = Q - (T : R)
    rw [mul_sub, sub_mul, mul_one, one_mul, sub_eq_iff_eq_add]
    rw [show Q - (T : R) + ((x : Rˣ).val * Q - Q) = (x : Rˣ).val * Q - (T : R) by abel]
    exact sub_left_inj.symm
  let u : unitriangularTensorGroup C e := ⟨U, (val_sub_one_mem_iff C e).mp (by
    rw [hUz]
    exact z.2)⟩
  have huz : (⟨(u : Rˣ).val - 1, (val_sub_one_mem_iff C e).mpr u.2⟩ : V) = z :=
    Subtype.ext hUz
  have hu := (hcond u).mpr (huz.symm ▸ hz)
  refine ⟨u, hu, fun v hv => ?_⟩
  have he := hLinj (((hcond v).mp hv).trans ((hcond u).mp hu).symm)
  exact Subtype.ext (Units.ext (sub_left_inj.mp (congrArg Subtype.val he)))

theorem conj_inv_mem_upperUnipotentGroup {t u : G}
    (ht : ∀ i, ∃ d, pointMatrices C e t i = Matrix.diagonal d)
    (hu : u ∈ upperUnipotentGroup C e) : t⁻¹ * u * t ∈ upperUnipotentGroup C e := by
  let v : G := t⁻¹ * u * t
  choose d hd using ht
  have hdne (i : K →+* ℂ) (k : Fin n) : d i k ≠ 0 := by
    intro hz
    have h := congrArg (fun M : Matrix (Fin n) (Fin n) (PadicAlgCl p) => M k k)
      (pointMatrices_inv_mul C e t i)
    simp only [hd, Matrix.mul_diagonal, hz, mul_zero, Matrix.one_apply_eq] at h
    exact zero_ne_one h
  have he : t * v = u * t := by dsimp only [v]; group
  have hentry (i : K →+* ℂ) (k l : Fin n) :
      d i k * pointMatrices C e v i k l = pointMatrices C e u i k l * d i l := by
    simpa only [pointMatrices_mul, hd, Matrix.diagonal_mul, Matrix.mul_diagonal] using
      congrArg (fun g : G => pointMatrices C e g i k l) he
  have hu' := (mem_upperUnipotentGroup_iff C e).mp hu
  apply (mem_upperUnipotentGroup_iff C e).mpr
  refine ⟨?_, fun i k => ?_, fun i k l hl => ?_⟩
  · simp [hu'.1]
  · apply mul_left_cancel₀ (hdne i k)
    simpa only [hu'.2.1, one_mul, mul_one] using hentry i k k
  · apply mul_left_cancel₀ (hdne i k)
    simpa only [hu'.2.2 i k l hl, zero_mul, mul_zero] using hentry i k l

/-- The torus commutator on the upper unipotent subgroup. -/
def upperUnipotentCommutator (t : G) (ht : ∀ i, ∃ d, pointMatrices C e t i = Matrix.diagonal d)
    (u : upperUnipotentGroup C e) : upperUnipotentGroup C e :=
  ⟨t⁻¹ * (u : G)⁻¹ * t * u, mul_mem (conj_inv_mem_upperUnipotentGroup C e ht (inv_mem u.2)) u.2⟩

private theorem commutator_eq_iff {H : Type*} [Group H] {t u y : H} :
    t⁻¹ * u⁻¹ * t * u = y ↔ t * u = u * (t * y) := by
  constructor
  · intro h
    rw [← h]
    group
  · intro h
    calc
      t⁻¹ * u⁻¹ * t * u = (u * t)⁻¹ * (t * u) := by group
      _ = y := by rw [h]; group

/-- At a regular diagonal point the torus commutator is a bijection. -/
theorem upperUnipotentCommutator_bijective (hn : 0 < n) {t : G}
    (ht : IsRegularDiagonalPoint (C := C) (e := e) t) :
    Function.Bijective (upperUnipotentCommutator C e t ht.diagonal) := by
  apply (Function.bijective_iff_existsUnique _).mpr
  intro y
  let T := pointTensorUnit t
  let Y := pointTensorUnit (y : G)
  let m := AlgebraInvolution.Points.multiplier σ.rationalInvolution S
  have hy : Y ∈ unitriangularTensorGroup C e := y.2.1
  have hmY : m y = 1 := ((mem_upperUnipotentGroup_iff C e).mp y.2).1
  have ht' := ht
  choose d hinj hd using ht'
  obtain ⟨U, hU, huniq⟩ := existsUnique_unitriangular_intertwiner C e
    (show ∀ i, C.coordinatesOver e (T : R) i = Matrix.diagonal (d i) from hd) hinj hy
  have hYfixed : (starS).inverseUnits Y = Y := by
    have h := (y : G).2
    change Y = AlgebraInvolution.scalarUnits (m y) * (starS).inverseUnits Y at h
    rw [hmY, map_one, one_mul] at h
    exact h.symm
  let B : Rˣ := AlgebraInvolution.scalarUnits (m t)
  have hB : B * (starS).inverseUnits T = T := by
    have h := t.2
    change T = B * (starS).inverseUnits T at h
    exact h.symm
  let U' : unitriangularTensorGroup C e :=
    ⟨(starS).inverseUnits (U : Rˣ), inverseUnits_mem_unitriangularTensorGroup C e hn U.2⟩
  have hU' : T * (U' : Rˣ) = (U' : Rˣ) * (T * Y) := by
    have h := congrArg (starS).inverseUnits hU
    simp only [map_mul, hYfixed] at h
    change (starS).inverseUnits T * (U' : Rˣ) =
      (U' : Rˣ) * ((starS).inverseUnits T * Y) at h
    calc
      T * (U' : Rˣ) = B * ((starS).inverseUnits T * (U' : Rˣ)) := by rw [← mul_assoc, hB]
      _ = (U' : Rˣ) * (T * Y) := by
        rw [h, ← mul_assoc, (AlgebraInvolution.scalarUnits_commute (m t) (U' : Rˣ)).eq]
        rw [mul_assoc, ← mul_assoc B, hB]
  have hUunitary : (U : Rˣ) ∈ (starS).unitary :=
    (congrArg Subtype.val (huniq U' hU')).symm
  let q : G := (starS).unitaryInclusion ⟨U, hUunitary⟩
  have hqU : pointTensorUnit q = (U : Rˣ) := rfl
  have hq : q ∈ upperUnipotentGroup C e := by
    change pointTensorUnit q ∈ unitriangularTensorGroup C e ∧ m q = 1
    exact ⟨hqU.symm ▸ U.2, rfl⟩
  have hinjUnit : Function.Injective (pointTensorUnit (σ := σ) (S := S)) := fun a b h =>
    pointMatrices_injective C e hn (congrArg (fun x : Rˣ => C.coordinatesOver e (x : R)) h)
  let u : upperUnipotentGroup C e := ⟨q, hq⟩
  refine ⟨u, Subtype.ext (commutator_eq_iff.mpr (hinjUnit ?_)), fun v hv => ?_⟩
  · simp only [map_mul]
    change T * pointTensorUnit q = pointTensorUnit q * (T * Y)
    rw [hqU]
    exact hU
  · have hV : pointTensorUnit (v : G) ∈ unitriangularTensorGroup C e := v.2.1
    have he := commutator_eq_iff.mp (congrArg Subtype.val hv)
    have hVeq : T * pointTensorUnit (v : G) = pointTensorUnit (v : G) * (T * Y) := by
      simpa only [map_mul] using congrArg (pointTensorUnit (σ := σ) (S := S)) he
    have hVU := congrArg Subtype.val (huniq ⟨_, hV⟩ hVeq)
    apply Subtype.ext
    exact hinjUnit (hVU.trans hqU.symm)

end Langlands.Shimura.KottwitzLocal
