import Langlands.Covering.KazhdanPatterson.KPSphericalRootCells

/-! # The simple-reflection recursion from torus commutators -/

noncomputable section

namespace Langlands.KazhdanPatterson.CoverSphericalModel

open GeneralLinear GeneralLinear.PositiveSpherical GeneralLinear.IntegralReduction
  GeneralLinear.Iwasawa Conductor Multiplicative

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m : ℕ} {E C : Type*} [Group E] [Group C]
  (M : CoverSphericalModel (ValuativeRel.valuation F) m E C)

local notation "v" => ValuativeRel.valuation F
local notation "K" => integralSubgroup (Valuation.integer (ValuativeRel.valuation F)) m
local notation "D" => ((M.ϖ ^ (M.n : ℤ) : Fˣ) : F)
local notation "q" => (LocalField.residueCardinality F : ℂ)

/-- Outside the covering lattice, the rank-one diagonal lift has a nontrivial
commutator character against integral diagonal elements. -/
def HasRootObstruction : Prop :=
  ∀ (i j : Fin (m+1)) (h : i.val + 1 = j.val) (x : Fˣ) (e : ℤ),
    FML.ord F (x : F) = e → ¬ (M.n : ℤ) ∣ e →
      ∃ (d : Fin (m+1) → Fˣ) (hd : diagonalUnits d ∈ K) (c : C),
        M.κ ⟨_, hd⟩ * M.rootTorus h x * (M.κ ⟨_, hd⟩)⁻¹ = M.ζ c * M.rootTorus h x ∧ M.χ c ≠ 1

lemma rootShellLaw_of_torus (ho : FML.ord F (M.ϖ : F) = 1) (hc : M.LatticeCommutesWithTorus)
    (hg : M.HasRootObstruction) : M.HasRootShellLaw := by
  intro b U _ _ hU i j h w hw z hz
  let k := integralPerm v w
  have hn := Nat.pos_of_ne_zero M.n_ne_zero
  refine ⟨fun x hx => M.rootAverage_pos h b U hU w z hz hx,
    fun x hx => M.rootAverage_unit h b U hU w hw z hz hx, ?_, ?_⟩
  · intro x hx hy
    obtain ⟨e, he⟩ := WithTop.ne_top_iff_exists.mp (ne_of_lt (lt_trans hx (WithTop.coe_lt_top (0 : ℤ))))
    have he0 : e < 0 := WithTop.coe_lt_coe.mp (he.trans_lt hx)
    have he1 : 0 < (M.n : ℤ) + e := by
      rw [FML.ord_mul, ord_power_uniformizer ho _, ← he, ← WithTop.coe_add, ← WithTop.coe_zero,
        WithTop.coe_lt_coe] at hy
      exact hy
    have hnd : ¬ (M.n : ℤ) ∣ e := by
      intro hd
      have hd' := Int.le_of_dvd (show 0 < -e by omega) (dvd_neg.mpr hd)
      omega
    have hx' : x ≠ 0 := (FML.ord_ne_top_iff F).mp (by rw [← he]; exact WithTop.coe_ne_top)
    obtain ⟨d, hd, c, heq, hne⟩ := hg i j h (Units.mk0 x hx') e he.symm hnd
    simp only [Units.val_mk0] at heq
    have hzero : (M.χ c : ℂ) * M.translatedAverage b U z k (M.rootTorus h x) =
        M.translatedAverage b U z k (M.rootTorus h x) := by
      rw [← M.translatedAverage_ζ b U z hz, ← heq, ← map_inv]
      have hi : (⟨_, hd⟩ : K)⁻¹ = ⟨_, show diagonalUnits d⁻¹ ∈ K from by rw [map_inv]; exact inv_mem hd⟩ :=
        Subtype.ext (map_inv diagonalUnits d).symm
      rw [hi, M.translatedAverage_κ_diag b U z hz hU w, M.translatedAverage_diag b U z hz]
    rw [M.rootAverage_nonpos h b U hU w hw z hz hx.le]
    exact (mul_eq_zero.mp (show ((M.χ c : ℂ) - 1) * M.translatedAverage b U z k (M.rootTorus h x) = 0 by
      rw [sub_mul, hzero, one_mul, sub_self])).resolve_left (fun h => hne (Units.ext (sub_eq_zero.mp h)))
  · intro x hx hy
    have hx' : x ≠ 0 := (FML.ord_ne_top_iff F).mp (ne_of_lt (lt_trans hx (WithTop.coe_lt_top (0 : ℤ))))
    have he := M.rootTorus_dilate h hc (Units.mk0 x hx')
    simp only [Units.val_mk0] at he
    rw [M.rootAverage_nonpos h b U hU w hw z hz hx.le, M.rootAverage_nonpos h b U hU w hw z hz hy,
      he, M.translatedAverage_t b U z hz, MonoidHom.mul_apply, Units.val_mul,
      M.latticeModulus_root h, mul_comm _ ((q ^ M.n)⁻¹)]

/-- The simple reflection recursion under two torus conditions. -/
theorem recursion_of_torus (ho : FML.ord F (M.ϖ : F) = 1) (hc : M.LatticeCommutesWithTorus)
    (hg : M.HasRootObstruction) : M.HasSphericalRecursion :=
  M.recursion_of_shell ho (M.rootShellLaw_of_torus ho hc hg)

/-- The simple reflection recursion for the ordinary general linear group. -/
theorem linear_recursion {π : Fˣ} (hπ : IsUniformizingElement (ValuativeRel.valuation F) π)
    (ho : FML.ord F (π : F) = 1) (χ : Fˣ →* ℂˣ)
    (hχ : ∀ a : Fˣ, GeneralLinear.scalar a ∈ K → χ a = 1) :
    (linearSphericalModel hπ χ hχ).HasSphericalRecursion := by
  apply recursion_of_torus _ ho
  · intro b a d hd
    change a = diagonalUnits d at hd
    change diagonalUnits (fun i => π ^ toAdd b i) * a = a * diagonalUnits (fun i => π ^ toAdd b i)
    rw [hd, ← map_mul, ← map_mul, mul_comm]
  · intro i j h x e he hnd
    exact absurd (one_dvd e) (show ¬ (1 : ℤ) ∣ e from hnd)

end Langlands.KazhdanPatterson.CoverSphericalModel
