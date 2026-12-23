import Langlands.Endoscopy.Weighted.DiagonalSections
import Langlands.Endoscopy.Weighted.InvariantInterpolation

/-! # Simultaneous interpolation on the cyclic diagonal pencil -/

noncomputable section
namespace Langlands.Endoscopy.Weighted.DiagonalPencil
open Ngo InvariantCoordinates Filter

set_option maxHeartbeats 950000
set_option backward.isDefEq.respectTransparency false

universe u
variable {k K : Type u} [Field k] [Finite k] [Field K] [Algebra k K] [Finite K]
  {n : ℕ} (P : DiagonalPencil k K n) {S : Type*} [AddCommGroup S] [Module k S]
  (q : P.Pair →ₗ[k] S)

/-- The graph of a linear restriction on sections of degree `m`. -/
def jetGraph (m : ℕ) : Submodule k (P.Pair × S) where
  carrier := {z | z.1 ∈ P.sections m ∧ q z.1 = z.2}
  zero_mem' := ⟨(P.sections m).zero_mem, map_zero q⟩
  add_mem' := by
    intro x y hx hy
    exact ⟨(P.sections m).add_mem hx.1 hy.1, (map_add q _ _).trans (congrArg₂ (· + ·) hx.2 hy.2)⟩
  smul_mem' := by
    intro c x hx
    exact ⟨(P.sections m).smul_mem c hx.1, (map_smul q c _).trans (congrArg (c • ·) hx.2)⟩

/-- The restriction only uses the prescribed infinitesimal neighbourhoods of the fibres. -/
def Supported (N M : ℕ) : Prop :=
  ∀ z : P.Pair, P.parameter true ^ N ∣ z.1 → P.parameter false ^ M ∣ z.2 → q z = 0

variable {P q} {N M : ℕ}

theorem Supported.eventually_lift [Finite S] (hv : P.Supported q N M) :
    ∀ᶠ m : ℕ in atTop, ∀ y ∈ LinearMap.range q, ∃ x, (x, y) ∈ P.jetGraph q m := by
  rw [eventually_all]
  intro y
  by_cases hy : y ∈ LinearMap.range q
  · obtain ⟨z, rfl⟩ := hy
    filter_upwards [P.eventually_sections N M z] with m hm _
    obtain ⟨x, hx, h₁, h₂⟩ := hm
    exact ⟨x, hx, sub_eq_zero.mp ((map_sub q x z).symm.trans (hv (x - z) h₁ h₂))⟩
  · exact Eventually.of_forall fun _ h => (hy h).elim

variable {ι U V : Type*} [AddCommGroup U] [AddCommGroup V] {D : RootDatum ι U V}
  [Module.Free ℤ U] [Module.Finite ℤ U] {T : ToralGenerators k D}
  {δ : rootsOfUnity n K →* D.Aut} {s : rootsOfUnity n K →* Module.End k S}

local notation "I" => Fin (Module.finrank ℤ U)

/-- One bound works for every compatible tuple of jet values. -/
theorem Supported.eventually_interpolate [Finite S] (hv : P.Supported q N M)
    (hq : ∀ ξ z, q (P.onPair ξ z) = s ξ (q z))
    (h : LinearAction T δ) (hu : IsUnit (Nat.card (rootsOfUnity n K) : k)) :
    ∀ᶠ m : ℕ in atTop, ∀ y : I → S, Compatible T δ s y → (∀ i, y i ∈ LinearMap.range q) →
      ∃ x : I → P.Pair, Compatible T δ P.onPair x ∧
        ∀ i, x i ∈ P.sections (m * T.degree i) ∧ q (x i) = y i := by
  obtain ⟨B, hB⟩ := eventually_atTop.1 hv.eventually_lift
  filter_upwards [eventually_ge_atTop B] with m hm y hy hr
  refine hy.interpolate h hu (fun d => P.jetGraph q (m * d)) ?_ ?_
  · intro d ξ x z hx
    change x ∈ P.sections (m * d) ∧ q x = z at hx
    exact ⟨P.onPair_mem ξ hx.1, (hq ξ x).trans (congrArg (s ξ) hx.2)⟩
  · intro i
    exact hB _ (hm.trans (Nat.le_mul_of_pos_right m (T.positive i))) _ (hr i)

end Langlands.Endoscopy.Weighted.DiagonalPencil
