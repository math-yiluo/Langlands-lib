import Langlands.Shimura.Coefficients.SimilitudeSpectralMonodromy
import Langlands.LinearAlgebra.SquareZeroMonodromyFiltration
import Langlands.AbelianScheme.Tate.SemiabelianModelWeights

/-! # Purity for a similitude with filtered monodromy -/

noncomputable section

open Module.End
open scoped TensorProduct

namespace Langlands.Shimura.AlgebraInvolution

open Langlands.LinearAlgebra Langlands.AbelianScheme

variable {V D Y : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
    [AddCommGroup D] [Module ℂ D] [AddCommGroup Y] [Module ℂ Y]

/-- The filtration on the complex realization together with the weights on its kernel. -/
def HasFilteredMonodromy (q : ℕ) (T N : Module.End ℂ V) (U : Module.End ℂ Y)
    (e : Y →ₗ[ℂ] V) (i : D →ₗ[ℂ] Y) : Prop :=
  HasSquareZeroFiltration T N U e i ∧ HasSemiabelianWeights q U i

variable {K A W : Type} [Field K] [Infinite K] [Algebra K ℂ] [Ring A] [Algebra K A]
  [AddCommGroup W] [Module K W] [FiniteDimensional K W] {σ : AlgebraInvolution K A}

local notation "B" => ℂ ⊗[K] A

omit [Infinite K] in
private theorem skew_difference (h : σ.Points ℂ) (hm : Points.multiplier σ ℂ h = 1)
    {X : B} (hx : (h.val.1 : B) = 1 + X) (hxx : X * X = 0) : σ.baseChange ℂ X = -X := by
  let τ := σ.baseChange ℂ
  have hu := (τ.mem_similitudes_iff h.val).mp h.property
  change (h.val.1 : B) * τ (h.val.1 : B) = algebraMap ℂ B (Points.multiplier σ ℂ h : ℂ) at hu
  rw [hm, Units.val_one, _root_.map_one, hx, τ.apply_add, τ.apply_one] at hu
  have hleft : (1 - X) * (1 + X) = 1 := by
    rw [sub_mul, one_mul, mul_add, mul_one, hxx, add_zero, add_sub_cancel_right]
  have he : 1 + τ X = 1 - X := by
    calc
      _ = ((1 - X) * (1 + X)) * (1 + τ X) := by rw [hleft, one_mul]
      _ = _ := by rw [mul_assoc, hu, mul_one]
  exact add_left_cancel (he.trans (sub_eq_add_neg _ _))

omit [Infinite K] in
private theorem right_action_of_adjoint (g : σ.Points ℂ) {q : ℕ}
    (hm : (Points.multiplier σ ℂ g : ℂ) = q) {X : B} (hx : σ.baseChange ℂ X = -X)
    (ht : (g.val.1 : B) * X = (q : ℂ) • X) : X * (g.val.1 : B) = X := by
  let τ := σ.baseChange ℂ
  let u := g.val.1
  have hu := (τ.mem_similitudes_iff g.val).mp g.property
  change (u : B) * τ (u : B) = algebraMap ℂ B (Points.multiplier σ ℂ g : ℂ) at hu
  rw [hm, Algebra.algebraMap_eq_smul_one] at hu
  have hs : τ (u : B) = (q : ℂ) • (↑u⁻¹ : B) := by
    calc
      _ = (↑u⁻¹ : B) * ((u : B) * τ (u : B)) := by rw [← mul_assoc, Units.inv_mul, one_mul]
      _ = _ := by rw [hu, mul_smul_comm, mul_one]
  have ht' := congrArg (fun z => τ z) ht
  change τ ((u : B) * X) = τ ((q : ℂ) • X) at ht'
  rw [τ.apply_mul, τ.apply_smul, show τ X = -X from hx, hs, mul_smul_comm,
    neg_mul, smul_neg, smul_neg, neg_inj] at ht'
  have hq : (q : ℂ) ≠ 0 := hm ▸ (Points.multiplier σ ℂ g).ne_zero
  have hxu := smul_right_injective B hq ht'
  change X * (u : B) = X
  calc
    _ = (X * (↑u⁻¹ : B)) * (u : B) := by rw [hxu]
    _ = _ := by rw [mul_assoc, Units.inv_mul, mul_one]

set_option maxHeartbeats 800000 in
/-- A trivial coefficient action of the inertia point removes the two exceptional
weights of a filtered similitude. -/
theorem AlgebraicRepresentation.isWeilNumber_of_filteredMonodromy [IsSemisimpleRing B]
    (ρ : σ.AlgebraicRepresentation W) {w : ℤ} (hw : ρ.HasRationalScalarWeight w)
    (φ : B →ₐ[ℂ] Module.End ℂ V) (hφ : Function.Injective φ)
    (g h : σ.Points ℂ) {q : ℕ} (hq : 1 < q) (hm : (Points.multiplier σ ℂ g : ℂ) = q)
    (hmh : Points.multiplier σ ℂ h = 1) (htriv : ρ.act ℂ h = 1)
    {U : Module.End ℂ Y} {e : Y →ₗ[ℂ] V} {i : D →ₗ[ℂ] Y}
    (hf : HasFilteredMonodromy q (φ (g.val.1 : B)) (φ (h.val.1 : B) - 1) U e i)
    (z : ℂ) (hz : HasEigenvalue (ρ.act ℂ g).toLinearMap z) :
    Cohomology.Weights.IsWeilNumber q w z := by
  let X := (h.val.1 : B) - 1
  let T := φ (g.val.1 : B)
  have hx : (h.val.1 : B) = 1 + X := by simp [X]
  have hf' : HasSquareZeroFiltration T (φ X) U e i := by
    rw [show φ X = φ (h.val.1 : B) - 1 by rw [show X = (h.val.1 : B) - 1 from rfl, _root_.map_sub, _root_.map_one]]
    exact hf.1
  obtain ⟨hs, he, h1, hwt⟩ := hf.2
  have := FiniteDimensional.of_injective e hf'.1
  have hxx : X * X = 0 := by
    apply hφ
    rw [_root_.map_mul, _root_.map_zero]
    ext x
    obtain ⟨d, hd⟩ := hf'.2.2.1.le (LinearMap.mem_range_self (φ X) x)
    exact (hf'.2.1 _).mpr ⟨i d, hd⟩
  have hsk := skew_difference h hmh hx hxx
  have ht : (g.val.1 : B) * X = (q : ℂ) • X := by
    apply hφ
    rw [_root_.map_mul, map_smul]
    exact hf'.mul_eq_smul he
  have hN : φ X * T = φ X := by
    change φ X * φ (g.val.1 : B) = _
    rw [← _root_.map_mul, right_action_of_adjoint g hm hsk ht]
  have hq1 : (q : ℂ) ≠ 1 := by exact_mod_cast hq.ne'
  have hq0 : (q : ℂ) ≠ 0 := by exact_mod_cast (one_pos.trans hq).ne'
  have hss := hf'.isSemisimple hN hs h1
  have hn : IsEigenspaceMonodromy φ T X q 1 :=
    ⟨hf'.bijOn hN h1 he hq1, fun _ ht => HasSquareZeroFiltration.eigenspace_le_ker hN ht⟩
  obtain ⟨b, hb, hb'⟩ := exists_squareZeroPair_of_isEigenspaceMonodromy φ hφ g hq0 hq1
    (hm.trans (mul_one _).symm) hss X hsk hn
  have hpoint : σ.squareZeroPoint b.upper b.upper_involution b.upper_square 1 = h := by
    apply Subtype.ext
    apply Prod.ext
    · apply Units.ext
      rw [squareZeroPoint_val, one_smul, hb, ← hx]
    · exact hmh.symm
  exact ρ.isWeilNumber_of_hasEigenvalue_semistableSimilitude hw φ hφ g hq hm hss b hb'
    (hpoint.symm ▸ htriv) (fun t ht htq ht1 => hwt t ((hf'.eigenvalue_or hN ht).resolve_left ht1) htq)
    z hz

end Langlands.Shimura.AlgebraInvolution
