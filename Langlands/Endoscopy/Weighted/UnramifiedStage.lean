import Langlands.Endoscopy.Weighted.PrimeDegree
import Langlands.ClassFieldTheory.Local.FiniteUnramifiedDegree
import Langlands.ClassFieldTheory.Local.FiniteUnramifiedFrobenius
import Langlands.ClassFieldTheory.Local.FiniteUnramifiedLocalField
import Langlands.LocalField.ResidueNormalization

/-! # Finite unramified fields for prime descent -/

noncomputable section
universe u

namespace Langlands.Endoscopy.Weighted.PrimeDescent
open ClassFieldTheory.Local LocalGalois.Separable LocalField Filter

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 120000

/-- A finite unramified Galois subextension in the chosen separable closure. -/
structure UnramifiedStage (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] where
  K : IntermediateField F (SeparableClosure F)
  [finite : FiniteDimensional F K]
  [galois : IsGalois F K]
  unramified : ArithmeticUnramified F K

namespace UnramifiedStage
attribute [instance] finite galois

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (P : UnramifiedStage F)

instance valuation : ValuativeRel P.K := FiniteExtension.valuativeRel F P.K

instance topology : TopologicalSpace P.K :=
  letI := FiniteExtension.normedField F P.K
  inferInstance

instance localField : IsNonarchimedeanLocalField P.K := FiniteExtension.isLocalField F P.K

instance valuativeExtension : ValuativeExtension F P.K :=
  spectralFiniteExtension_valuativeExtension F P.K

theorem le_inertia : P.K ≤ inertiaFixedField F :=
  (finiteUnramifiedMaximality F P.K).mpr P.unramified

def frobenius : P.K ≃ₐ[F] P.K := finiteUnramifiedFrobenius F P.K P.unramified

theorem generates (σ : P.K ≃ₐ[F] P.K) : σ ∈ Subgroup.zpowers P.frobenius :=
  finiteUnramifiedFrobenius_generates F P.K P.unramified σ

theorem residue : residueCardinality P.K = residueCardinality F ^ Module.finrank F P.K :=
  spectralFiniteExtensionResidue_card F P.K P.unramified

theorem ord (x : F) : FML.ord P.K (algebraMap F P.K x) = FML.ord F x := by
  by_cases hx : x = 0
  · simp [hx]
  have he : localRamificationFactor F P.K = 1 :=
    localRamificationFactor_eq_one_of_arithmeticUnramified F P.K P.unramified
  have h := normalizedUnitOrder_map F P.K (Units.mk0 x hx)
  rw [he, Nat.cast_one, one_mul] at h
  rw [FML.ord_of_ne_zero _ ((map_ne_zero _).mpr hx), FML.ord_of_ne_zero _ hx]
  exact congrArg (fun z : ℤ => (z : WithTop ℤ)) h

variable (F)

/-- The unramified field of any prescribed positive degree. -/
def ofDegree (n : ℕ) (hn : 0 < n) : UnramifiedStage F where
  K := finiteUnramifiedFieldOfDegree F n hn
  unramified := finiteUnramifiedFieldOfDegree_unramified F n hn

theorem finrank_ofDegree (n : ℕ) (hn : 0 < n) :
    Module.finrank F (ofDegree F n hn).K = n :=
  finiteUnramifiedFieldOfDegree_finrank F n hn

/-- Use degree one at the indices where the prime degree formula need
not give a positive integer congruent to one modulo the period. -/
def atIndex (m ℓ : ℕ) : UnramifiedStage F :=
  if h : 0 < m ∧ ℓ.Prime ∧ m < ℓ then
    ofDegree F (degree m ℓ) (degree_pos m h.2.1)
  else ofDegree F 1 Nat.one_pos

theorem congruence (m ℓ : ℕ) :
    Module.finrank F (atIndex F m ℓ).K ≡ 1 [MOD m] := by
  by_cases h : 0 < m ∧ ℓ.Prime ∧ m < ℓ
  · rw [atIndex, dite_eq_left h, finrank_ofDegree]
    exact degree_modEq h.1 h.2.1 h.2.2
  · rw [atIndex, dite_eq_right h, finrank_ofDegree]

theorem eventual_finrank {m : ℕ} (hm : 0 < m) :
    ∀ᶠ ℓ in atTop, Nat.Prime ℓ → Module.finrank F (atIndex F m ℓ).K = degree m ℓ := by
  filter_upwards [eventually_gt_atTop m] with ℓ hℓ hp
  rw [atIndex, dite_eq_left ⟨hm, hp, hℓ⟩, finrank_ofDegree]

theorem eventual_residue {m : ℕ} (hm : 0 < m) :
    ∀ᶠ ℓ in atTop, Nat.Prime ℓ →
      residueCardinality (atIndex F m ℓ).K = residueCardinality F ^ degree m ℓ := by
  filter_upwards [eventual_finrank F hm] with ℓ hℓ hp
  rw [residue, hℓ hp]

end UnramifiedStage
end Langlands.Endoscopy.Weighted.PrimeDescent
