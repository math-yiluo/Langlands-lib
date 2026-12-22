import Langlands.Endoscopy.Weighted.ToralMatch
import Langlands.Ngo.ToralInertia

/-! # The square root near one of a ratio of root values -/

noncomputable section
namespace Langlands.Endoscopy.Weighted
open Nonstandard LocalField LocalGalois.Separable toralCoordinate

/-- A square root in the principal units. -/
structure PrincipalSquareRoot {K : Type*} [Field K] (v : AddValuation K (WithTop ℝ))
    (a : K) (z : Kˣ) : Prop where
  sq : (z : K) ^ 2 = a
  close : 0 < v ((z : K) - 1)

namespace PrincipalSquareRoot
variable {K : Type*} [Field K] {v : AddValuation K (WithTop ℝ)} {a : K} {z w : Kˣ}

theorem unique (hz : PrincipalSquareRoot v a z) (hw : PrincipalSquareRoot v a w)
    (h2 : v 2 = 0) : z = w := by
  apply Units.ext
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp (hz.sq.trans hw.sq.symm) with h | h
  · exact h
  have hp := v.map_lt_add hz.close hw.close
  rw [h, show -(w : K) - 1 + (w - 1) = -2 by ring, v.map_neg, h2] at hp
  exact (lt_irrefl _ hp).elim

theorem map (hz : PrincipalSquareRoot v a z) (σ : K ≃+* K) (hs : ∀ x, v (σ x) = v x) :
    PrincipalSquareRoot v (σ a) (Units.map σ.toMonoidHom z) := by
  constructor
  · change (σ (z : K)) ^ 2 = _
    rw [← map_pow, hz.sq]
  · change 0 < v (σ (z : K) - 1)
    rw [← map_one σ, ← map_sub, hs]
    exact hz.close

theorem existsUnique [IsSepClosed K] (h2 : v 2 = 0) (ha : 0 < v (a - 1)) :
    ∃! z, PrincipalSquareRoot v a z := by
  have hn : (2 : K) ≠ 0 := v.ne_top_iff.mp (by simp [h2])
  let _ : NeZero ((2 : ℕ) : K) := ⟨by simpa using hn⟩
  obtain ⟨x, hx⟩ := IsSepClosed.exists_pow_nat_eq a 2
  have h : ∃ y : K, y ^ 2 = a ∧ 0 < v (y - 1) := by
    by_cases h : 0 < v (x - 1)
    · exact ⟨x, hx, h⟩
    refine ⟨-x, by rw [neg_sq, hx], ?_⟩
    rw [show -x - 1 = -(x + 1) by ring, v.map_neg]
    rw [← hx, show x ^ 2 - 1 = (x - 1) * (x + 1) by ring, v.map_mul] at ha
    exact lt_of_lt_of_le ha (add_le_of_nonpos_left (le_of_not_gt h))
  obtain ⟨y, hy, hp⟩ := h
  have hy0 : y ≠ 0 := by
    intro he
    simp [he] at hp
  let z := Units.mk0 y hy0
  have hz : PrincipalSquareRoot v a z := ⟨hy, hp⟩
  exact ⟨z, hz, fun _ hw => hw.unique hz h2⟩

end PrincipalSquareRoot

universe u
namespace PrimeDescent.UnramifiedStage
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000
set_option synthInstance.maxHeartbeats 120000
set_option maxRecDepth 12000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {D : BasedDatum} (P : UnramifiedStage F)
  [Algebra F (SeparableClosure P.K)] [IsScalarTower F P.K (SeparableClosure P.K)]

local notation "Ω" => SeparableClosure F
local notation "L" => SeparableClosure P.K
local notation "ν" => algebraicExtensionAddValuation F Ω
local notation "μ" => algebraicExtensionAddValuation P.K L

theorem valuation_le_iff (a b : Ω) : μ (P.closureEquiv a) ≤ μ (P.closureEquiv b) ↔ ν a ≤ ν b := by
  simp only [algebraicExtensionAddValuation, logAdditiveValuation_le_iff]
  exact Geometry.Building.MaximalUnramified.sepClosureValuation_le_iff F P.K
    (intermediateSepClosureEquiv F P.K) b a

theorem valuation_lt_iff (a b : Ω) : μ (P.closureEquiv a) < μ (P.closureEquiv b) ↔ ν a < ν b := by
  rw [← not_le, P.valuation_le_iff, not_le]

namespace ToralMatch
variable {P} {n : ℕ} {X : ToralPoint D (SeparableClosure F)}
  {Y : ToralPoint D (SeparableClosure P.K)}

theorem ratio (h : P.ToralMatch n X Y) (i : D.I) :
    0 < μ (Y (D.datum.root i) / P.closureEquiv (X (D.datum.root i)) - 1) := by
  let χ := D.datum.root i
  have hd : ν (X χ) < ν (pullValues P.closureEquiv Y χ - X χ) := (h.roots i).trans_le (h.jet χ)
  rw [← P.valuation_lt_iff, map_sub, pullValues_apply] at hd
  have hx : P.closureEquiv (X χ) ≠ 0 := (μ).ne_top_iff.mp (hd.trans_le le_top).ne
  by_contra! hn
  have he : μ (Y χ / P.closureEquiv (X χ) - 1) + μ (P.closureEquiv (X χ)) ≤
      μ (P.closureEquiv (X χ)) := add_le_of_nonpos_left hn
  rw [← AddValuation.map_mul, sub_mul, div_mul_cancel₀ _ hx, one_mul] at he
  exact hd.not_ge he

theorem two (hv : ∀ d : ℕ, d ∣ Nat.card D.datum.weylGroup → ν (d : Ω) = 0)
    (i : D.I) : μ 2 = 0 := by
  have hd := orderOf_dvd_natCard (RootPairing.weylGroup.ofIdx D.datum i)
  rw [orderOf_eq_prime (Ngo.ToralWeyl.reflection_sq D.datum i)
    (Ngo.ToralWeyl.reflection_ne D.datum i)] at hd
  have h2 : ν 2 = 0 := by simpa using hv _ hd
  have he := le_antisymm ((P.valuation_le_iff 2 1).mpr (by simp [h2]))
    ((P.valuation_le_iff 1 2).mpr (by simp [h2]))
  rw [show P.closureEquiv 2 = 2 by rw [← one_add_one_eq_two, map_add, map_one, one_add_one_eq_two],
    map_one, AddValuation.map_one] at he
  exact he

theorem root_sqrt (h : P.ToralMatch n X Y)
    (hv : ∀ d : ℕ, d ∣ Nat.card D.datum.weylGroup → ν (d : Ω) = 0) (i : D.I) :
    ∃! z, PrincipalSquareRoot μ (Y (D.datum.root i) / P.closureEquiv (X (D.datum.root i))) z :=
  PrincipalSquareRoot.existsUnique (two (P := P) hv i) (h.ratio i)

variable (h : P.ToralMatch n X Y)
  (hv : ∀ d : ℕ, d ∣ Nat.card D.datum.weylGroup →
    algebraicExtensionAddValuation F (SeparableClosure F) (d : SeparableClosure F) = 0)

/-- The unique square root of the root ratio congruent to one. -/
def rootSqrt (i : D.I) : Lˣ := (h.root_sqrt hv i).exists.choose

theorem rootSqrt_spec (i : D.I) :
    PrincipalSquareRoot μ (Y (D.datum.root i) / P.closureEquiv (X (D.datum.root i)))
      (h.rootSqrt hv i) :=
  (h.root_sqrt hv i).exists.choose_spec

theorem rootSqrt_neg {i j : D.I} (he : D.datum.root j = - D.datum.root i) :
    h.rootSqrt hv j = h.rootSqrt hv i := by
  have hj := h.rootSqrt_spec hv j
  rw [he, map_neg, map_neg, map_neg, neg_div_neg_eq] at hj
  exact hj.unique (h.rootSqrt_spec hv i) (two (P := P) hv i)

theorem rootSqrt_map (τ : Gal(L/P.K)) {i j : D.I}
    (hx : τ (P.closureEquiv (X (D.datum.root i))) = P.closureEquiv (X (D.datum.root j)))
    (hy : τ (Y (D.datum.root i)) = Y (D.datum.root j)) :
    τ (h.rootSqrt hv i : L) = (h.rootSqrt hv j : L) := by
  have ht := (h.rootSqrt_spec hv i).map τ.toRingEquiv
    (algebraicExtensionAddValuation_invariant P.K L τ)
  change PrincipalSquareRoot _ (τ (_ / _)) _ at ht
  rw [map_div₀, hx, hy] at ht
  exact congrArg Units.val (ht.unique (h.rootSqrt_spec hv j) (two (P := P) hv j))

end ToralMatch
end PrimeDescent.UnramifiedStage
end Langlands.Endoscopy.Weighted
