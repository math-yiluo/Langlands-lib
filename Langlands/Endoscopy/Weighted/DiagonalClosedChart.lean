import Langlands.Endoscopy.Weighted.DiagonalClosedExpansion
import Langlands.Endoscopy.Weighted.DiagonalClosedDegree
import Langlands.Endoscopy.Weighted.UnramifiedRestriction
import Langlands.Endoscopy.Weighted.DiagonalSimpleValuation

/-! # Local charts at arbitrary closed points -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagonalPencil.ClosedExpansion
open LocalField Langlands.Galois.FiniteField
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1700000
set_option synthInstance.maxHeartbeats 150000

universe u v w
variable {k K : Type u} [Field k] [Finite k] [Field K] [Algebra k K] [Finite K]
  {n : ℕ} {P : DiagonalPencil k K n} {s : Bool} {Q : Ideal (P.rationalPatch s)}
  (C : P.ClosedExpansion s Q) {F : Type v} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {Δ : Type*} [Group Δ] [Finite Δ] {δ : UnramifiedQuotient F Δ}
  {l L : Type w} [Field l] [Finite l] [Field L] [Finite L] [Algebra l L]
  [Algebra k l] [Algebra k L] [IsScalarTower k l L]
  [Algebra l (SeparableClosure F)] [Algebra k (SeparableClosure F)]
  [IsScalarTower k l (SeparableClosure F)]
  (U : UnramifiedSeries δ l L) (j : (P.rationalPatch s ⧸ Q) →ₐ[k] L)

local notation "Ω" => SeparableClosure F
local notation "ν" => algebraicExtensionAddValuation F Ω

/-- The closed point expansion evaluated in the local separable closure. -/
def localMap : P.rationalPatch s →ₐ[k] Ω :=
  (U.embed.restrictScalars k).comp (C.series j)

theorem integral (a : P.rationalPatch s) : 0 ≤ ν (C.localMap U j a) := U.integral _

theorem parameter_value : ν (C.localMap U j C.t.val) = 1 := by
  change ν (U.embed (C.series j C.t.val)) = _
  rw [C.parameter, U.parameter, WithTop.coe_one]

variable [Q.IsMaximal]

theorem localMap_injective : Function.Injective (C.localMap U j) :=
  U.injective.comp (C.injective j)

theorem mem_iff (a : P.rationalPatch s) : a ∈ Q ↔ 0 < ν (C.localMap U j a) := by
  let v := AddValuation.comap (C.localMap U j).toRingHom ν
  let I := centre v (C.integral U j)
  have hi : Q = I := by
    apply Ideal.IsMaximal.eq_of_le inferInstance (centre_isPrime v (C.integral U j)).ne_top
    intro b hb
    obtain ⟨f, hf⟩ := PowerSeries.X_dvd_iff.mpr (show PowerSeries.constantCoeff (C.series j b) = 0 by
      rw [C.reduction, Ideal.Quotient.eq_zero_iff_mem.mpr hb, map_zero])
    change 0 < ν (U.embed (C.series j b))
    rw [hf, map_mul, AddValuation.map_mul, U.parameter, WithTop.coe_one]
    exact lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right (U.integral f))
  exact Iff.of_eq (congrArg (fun J : Ideal (P.rationalPatch s) => a ∈ J) hi)

theorem outside {a : P.rationalPatch s} (ha : a ∉ Q) : ν (C.localMap U j a) = 0 :=
  le_antisymm (not_lt.mp (mt (C.mem_iff U j a).mpr ha)) (C.integral U j a)

variable [NeZero n]

theorem equivariant (hc : Nat.card l = Nat.card (P.deckFixed s ⧸ Q.under (P.deckFixed s)))
    (ho : orderOf (P.deckFrob s Q) ∣ Nat.card Δ) (τ : Gal(Ω/F)) (a : P.rationalPatch s) :
    τ (C.localMap U j a) = C.localMap U j (P.rationalDeck s
      (U.frobeniusHom (P.deckFrob s Q) ho (δ.proj τ)) a) := by
  have hf (x : L) : (arithmetic l L).toRingHom x =
      x ^ Nat.card (P.deckFixed s ⧸ Q.under (P.deckFixed s)) := by
    rw [← hc]
    exact arithmetic_apply l L x
  exact U.equivariant (P.deckFrob s Q) ho (C.series j)
    (C.frobenius j (arithmetic l L).toRingHom hf) τ a

end Langlands.Endoscopy.Weighted.DiagonalPencil.ClosedExpansion
