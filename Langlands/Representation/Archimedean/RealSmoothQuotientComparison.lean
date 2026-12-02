import Langlands.Representation.Archimedean.RealSmoothCompactFiniteMap
import Langlands.Representation.Archimedean.SmoothInvariantQuotient

/-! # Comparing real smooth quotients along an equivariant injection -/

noncomputable section

open scoped Matrix.Norms.Operator

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

open DerivativeSmoothVectors RealSmoothCompactFiniteMap

universe uE uF

variable {n : ℕ} {E : Type uE} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {F : Type uF} [NormedAddCommGroup F] [NormedSpace ℂ F] [CompleteSpace F]

local notation "I" => matrixModel ℝ n
local notation "G" => Langlands.GeneralLinear n ℝ
local notation:max "D" R:max => DerivativeSmoothVectors I R
local notation:max "V" R:max => smoothKFinite ℝ n R

variable (R : Langlands.GeneralLinear n ℝ →* (E →L[ℂ] E))
  (S : Langlands.GeneralLinear n ℝ →* (F →L[ℂ] F))

/-- If a smooth injection maps one closed invariant subspace onto another,
the induced injection of genuine smooth quotients is surjective exactly when
the original map is surjective. Compact-finite surjectivity also descends. -/
def RealSmoothQuotientComparisonStatement : Prop :=
  have := ‹CompleteSpace E›;
  have := ‹CompleteSpace F›;
  IsContinuousRepresentation R → IsContinuousRepresentation S →
    ∀ (T : D R →L[ℂ] D S), Function.Injective T →
      (∀ (g : G) x, T (representation I R g x) = representation I S g (T x)) →
      (∀ y ∈ V S, ∃ x ∈ V R, T x = y) →
      ∀ (W : Submodule ℂ (D R)) (Z : Submodule ℂ (D S)),
        IsClosed (W : Set (D R)) → IsClosed (Z : Set (D S)) →
        ∀ (hW : ∀ (g : G) x, x ∈ W → representation I R g x ∈ W)
          (hZ : ∀ (g : G) y, y ∈ Z → representation I S g y ∈ Z),
          W.map T.toLinearMap = Z →
          let R₀ := banachQuotientRepresentation R (smoothNormClosure R W) (smoothNormClosure_invariant R W hW)
          let S₀ := banachQuotientRepresentation S (smoothNormClosure S Z) (smoothNormClosure_invariant S Z hZ)
          IsContinuousRepresentation R₀ ∧ IsContinuousRepresentation S₀ ∧
          ∃ (P : D R →L[ℂ] D R₀) (Q : D S →L[ℂ] D S₀) (B : D R₀ →L[ℂ] D S₀),
            Function.Surjective P ∧ P.toLinearMap.ker = W ∧
            (∀ g x, P (representation I R g x) = representation I R₀ g (P x)) ∧
            Function.Surjective Q ∧ Q.toLinearMap.ker = Z ∧
            (∀ g y, Q (representation I S g y) = representation I S₀ g (Q y)) ∧
            (∀ x, B (P x) = Q (T x)) ∧ Function.Injective B ∧
            (∀ g x, B (representation I R₀ g x) = representation I S₀ g (B x)) ∧
            (∀ y ∈ V S₀, ∃ x ∈ V R₀, B x = y) ∧
            (Function.Surjective B ↔ Function.Surjective T)

set_option maxHeartbeats 800000 in
theorem realSmoothQuotientComparison : RealSmoothQuotientComparisonStatement R S := by
  intro hR hS T hTi hTG hTF W Z hWc hZc hW hZ hImg R₀ S₀
  obtain ⟨hR₀, P, hPs, hPo, hPk, hPG, _⟩ := smoothInvariantQuotient R hR W hWc hW
  obtain ⟨hS₀, Q, hQs, _, hQk, hQG, _⟩ := smoothInvariantQuotient S hS Z hZc hZ
  have hZmem (x : D R) (hx : x ∈ W) : T x ∈ Z := hImg ▸ Submodule.mem_map_of_mem hx
  have hker : P.toLinearMap.ker ≤ (Q.toLinearMap.comp T.toLinearMap).ker := by
    intro x hx
    change T x ∈ Q.toLinearMap.ker
    rw [hQk]
    exact hZmem x (hPk ▸ hx)
  let e := P.toLinearMap.quotKerEquivOfSurjective hPs
  let B₀ : D R₀ →ₗ[ℂ] D S₀ :=
    (P.toLinearMap.ker.liftQ (Q.toLinearMap.comp T.toLinearMap) hker).comp e.symm.toLinearMap
  have hB₀ (x : D R) : B₀ (P x) = Q (T x) := by
    have he : e.symm (P x) = Submodule.Quotient.mk x := by rw [LinearEquiv.symm_apply_eq]; rfl
    change P.toLinearMap.ker.liftQ (Q.toLinearMap.comp T.toLinearMap) hker (e.symm (P x)) = _
    rw [he, Submodule.liftQ_apply]
    rfl
  let B : D R₀ →L[ℂ] D S₀ := ⟨B₀,
    (hPo.isQuotientMap P.continuous hPs).continuous_iff.mpr
      ((show (B₀ : D R₀ → D S₀) ∘ P = Q ∘ T from funext hB₀).symm ▸ Q.continuous.comp T.continuous)⟩
  have hB (x : D R) : B (P x) = Q (T x) := hB₀ x
  have hBc (g : G) (x : D R₀) : B (representation I R₀ g x) = representation I S₀ g (B x) := by
    obtain ⟨y, rfl⟩ := hPs x
    rw [← hPG, hB, hB, hTG, hQG]
  have hK (x : D R) : Q (T x) = 0 ↔ x ∈ W := by
    change T x ∈ Q.toLinearMap.ker ↔ x ∈ W
    rw [hQk, ← hImg]
    constructor
    · rintro ⟨w, hw, he⟩
      exact hTi he ▸ hw
    · exact fun hw => Submodule.mem_map_of_mem hw
  have hi : Function.Injective B := by
    intro x y he
    obtain ⟨a, rfl⟩ := hPs x
    obtain ⟨b, rfl⟩ := hPs y
    rw [hB, hB] at he
    have ha : a - b ∈ W := (hK (a - b)).mp (by rw [map_sub, map_sub, he, sub_self])
    rw [← hPk] at ha
    change P (a - b) = 0 at ha
    exact sub_eq_zero.mp (by simpa only [map_sub] using ha)
  have hFin : ∀ y ∈ V S₀, ∃ x ∈ V R₀, B x = y := by
    intro y hy
    obtain ⟨b, hb, hbQ⟩ := realSmoothCompactFiniteLifting n F _ S S₀ Q hS hS₀ hQs
      (fun k x => hQG (Unitary.toUnits k) x) y hy
    obtain ⟨a, ha, haT⟩ := hTF b hb
    let a₀ := compactFiniteMap P (fun k x => hPG (Unitary.toUnits k) x) ⟨a, ha⟩
    exact ⟨P a, a₀.2, by rw [hB, haT, hbQ]⟩
  refine ⟨hR₀, hS₀, P, Q, B, hPs, hPk, hPG, hQs, hQk, hQG, hB, hi, hBc, hFin, ?_⟩
  constructor
  · intro hs y
    obtain ⟨x, hx⟩ := hs (Q y)
    obtain ⟨a, rfl⟩ := hPs x
    rw [hB] at hx
    have hy : y - T a ∈ Z := hQk ▸ (show y - T a ∈ Q.toLinearMap.ker from
      LinearMap.mem_ker.mpr (by
        change Q (y - T a) = 0
        rw [map_sub, hx, sub_self]))
    rw [← hImg] at hy
    obtain ⟨b, _, hb⟩ := hy
    exact ⟨b + a, by rw [map_add, show T b = y - T a from hb, sub_add_cancel]⟩
  · intro hs y
    obtain ⟨a, rfl⟩ := hQs y
    obtain ⟨b, rfl⟩ := hs a
    exact ⟨P b, hB b⟩

end Langlands.Archimedean
