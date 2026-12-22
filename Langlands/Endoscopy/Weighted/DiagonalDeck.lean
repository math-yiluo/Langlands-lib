import Langlands.Endoscopy.Weighted.DiagonalPencil
import Langlands.Endoscopy.Weighted.DiagonalChart

/-! # Free cyclic action on both split charts -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagonalPencil
open Langlands.Galois.FiniteField

universe u v
variable {k : Type u} {K : Type v} [Field k] [Finite k] [Field K] [Algebra k K] [Finite K]
    {n : ℕ} (P : DiagonalPencil k K n) (side : Bool)

/-- The `true` chart has `y = 1` and the `false` chart has `x = 1`. -/
def chart : DiagonalChart K Gal(K/k) where
  a σ := if side then σ P.a else 1
  b σ := if side then 1 else σ P.a
  ne σ := by cases side <;> simp [P.ne]
  separate σ τ h := by
    cases side
    · simpa using sub_ne_zero.mpr (P.separate.ne h.symm)
    · simpa using sub_ne_zero.mpr (P.separate.ne h)

theorem slope_ne (σ : Gal(K/k)) : (P.chart side).b σ ≠ 0 := by
  cases side <;> simp [chart, P.ne]

abbrev Patch := (P.chart side).Coord n

/-- Pullback by the diagonal scaling corresponding to `ξ`. -/
def scale (ξ : rootsOfUnity n K) : P.Patch side →ₐ[K] P.Patch side :=
  (P.chart side).lift n ((P.chart side).t n)
    (fun σ => algebraMap K _ (σ ξ.val.val) * (P.chart side).z n σ) (by
      intro σ
      rw [mul_pow, ← map_pow, ← map_pow, (mem_rootsOfUnity' n ξ.val).mp ξ.property,
        map_one, map_one, one_mul, DiagonalChart.z_pow])

@[simp] theorem scale_t (ξ : rootsOfUnity n K) :
    P.scale side ξ ((P.chart side).t n) = (P.chart side).t n := by
  rw [scale, DiagonalChart.lift_t]

@[simp] theorem scale_z (ξ : rootsOfUnity n K) (σ : Gal(K/k)) :
    P.scale side ξ ((P.chart side).z n σ) =
      algebraMap K _ (σ ξ.val.val) * (P.chart side).z n σ := by
  rw [scale, DiagonalChart.lift_z]

@[simp] theorem scale_one : P.scale side 1 = AlgHom.id K _ := by
  apply (P.chart side).hom_ext n
  · simp
  · intro σ
    simp

theorem scale_mul (ξ η : rootsOfUnity n K) :
    P.scale side (ξ * η) = (P.scale side ξ).comp (P.scale side η) := by
  apply (P.chart side).hom_ext n
  · simp
  · intro σ
    simp only [AlgHom.comp_apply, scale_z, Subgroup.coe_mul, Units.val_mul,
      map_mul, AlgHom.commutes]
    ring

/-- The deck action of the constant group of roots of unity of the splitting field. -/
def deck : rootsOfUnity n K →* (P.Patch side ≃ₐ[K] P.Patch side) where
  toFun ξ := AlgEquiv.ofAlgHom (P.scale side ξ) (P.scale side ξ⁻¹)
    (by rw [← scale_mul, mul_inv_cancel, scale_one])
    (by rw [← scale_mul, inv_mul_cancel, scale_one])
  map_one' := AlgEquiv.ext fun x => DFunLike.congr_fun (P.scale_one side) x
  map_mul' ξ η := AlgEquiv.ext fun x => DFunLike.congr_fun (P.scale_mul side ξ η) x

theorem deck_apply (ξ : rootsOfUnity n K) (x : P.Patch side) :
    P.deck side ξ x = P.scale side ξ x := rfl

variable [NeZero n]

include P in
private theorem arithmetic_ne (hn : n ≠ 1) : arithmetic k K ≠ 1 := by
  intro he
  have h := P.frobenius 1
  rw [he, one_mul, AlgEquiv.one_apply, AlgEquiv.one_apply] at h
  have hz : P.z 1 ≠ 0 := by
    intro hz
    have ha := P.root 1
    rw [hz, zero_pow (NeZero.ne n), AlgEquiv.one_apply] at ha
    exact P.ne ha.symm
  have hζ : P.ζ = 1 := mul_right_cancel₀ hz (h.symm.trans (one_mul _).symm)
  exact hn (Nat.eq_one_of_dvd_one ((P.primitive.pow_eq_one_iff_dvd 1).mp (by rwa [pow_one])))

/-- Even for points valued in nonzero rings, two distinct scalings never agree. -/
theorem deck_free {R : Type*} [CommRing R] [Nontrivial R] (f : P.Patch side →+* R)
    {ξ η : rootsOfUnity n K} (h : ∀ x, f (P.deck side ξ x) = f (P.deck side η x)) : ξ = η := by
  by_cases hn : n = 1
  · subst n
    apply Subtype.ext
    have hξ := (mem_rootsOfUnity 1 _).mp ξ.property
    have hη := (mem_rootsOfUnity 1 _).mp η.property
    rw [pow_one] at hξ hη
    exact hξ.trans hη.symm
  by_contra hne
  have hz (σ : Gal(K/k)) : f ((P.chart side).z n σ) = 0 := by
    have he := h ((P.chart side).z n σ)
    rw [deck_apply, deck_apply, scale_z, scale_z, map_mul, map_mul, ← sub_eq_zero,
      ← sub_mul, ← map_sub, ← map_sub] at he
    have hu : IsUnit (σ ξ.val.val - σ η.val.val) :=
      isUnit_iff_ne_zero.mpr (sub_ne_zero.mpr (fun hh =>
        hne (rootsOfUnity.coe_injective (σ.injective hh))))
    exact (hu.map (algebraMap K (P.Patch side)) |>.map f).mul_right_eq_zero.mp he
  have hr (σ : Gal(K/k)) : f ((P.chart side).rhs n ((P.chart side).t n) σ) = 0 := by
    rw [← DiagonalChart.z_pow, map_pow, hz, zero_pow (NeZero.ne n)]
  obtain ⟨x, y, he⟩ := (P.chart side).coprime n ((P.chart side).t n) (P.arithmetic_ne hn)
  have e := congrArg f he
  rw [map_add, map_mul, map_mul, hr, hr, mul_zero, mul_zero, zero_add, map_one] at e
  exact zero_ne_one e

/-- The prescribed points at parameter zero in both charts. -/
def origin : P.Patch side →ₐ[K] K :=
  (P.chart side).lift n 0 (fun σ => if side then P.z σ else 1) (by
    intro σ
    cases side <;> simp [DiagonalChart.rhs, chart, zero_pow (NeZero.ne n), P.root])

@[simp] theorem origin_t : P.origin side ((P.chart side).t n) = 0 := by
  rw [origin, DiagonalChart.lift_t]

@[simp] theorem origin_z (σ : Gal(K/k)) :
    P.origin side ((P.chart side).z n σ) = if side then P.z σ else 1 := by
  rw [origin, DiagonalChart.lift_z]

end Langlands.Endoscopy.Weighted.DiagonalPencil
