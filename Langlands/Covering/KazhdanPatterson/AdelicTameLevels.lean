import Langlands.Covering.KazhdanPatterson.AdelicSteinbergLevels

/-! # The adelic Kazhdan–Patterson extension with integral levels -/

namespace Langlands.KazhdanPatterson

open Covering.BrylinskiDeligne
open Filter Set
open Matrix (SpecialLinearGroup)
open scoped RestrictedProduct

attribute [local instance] trivialCoefficientAction

universe u v

section Levels

variable {ι : Type v} {E : ι → Type u} [∀ i, Field (E i)] {r : ℕ}
  (O : ∀ i, Subring (E i)) (S : Set ι)

/-- Use integral linear levels on the good places and the identity level elsewhere. -/
noncomputable def adelicTameLinearLevel (r : ℕ) (i : ι) : Subgroup (GeneralLinear r (E i)) := by
  classical
  exact if i ∈ S then GeneralLinearGroup.integralSubgroup (Fin r) (O i) else ⊥

theorem eventually_le_adelicTameLinearLevel (hS : ∀ᶠ i in cofinite, i ∈ S) :
    ∀ᶠ i in cofinite, GeneralLinearGroup.integralSubgroup (Fin r) (O i) ≤ adelicTameLinearLevel O S r i := by
  filter_upwards [hS] with i hi
  simp [adelicTameLinearLevel, hi]

variable {J : ∀ i, Subgroup (SpecialLinearGroup (Fin (r + 1)) (E i))}

/-- At an integral place the determinant embedding preserves the levels. At the other places
it carries the identity into the chosen special-linear level. -/
theorem mapsTo_adelicTameLinearLevel (hJ : ∀ i ∈ S, J i = integralSpecialLinear (r + 1) (O i)) (i : ι) :
    MapsTo (determinantEmbedding : GeneralLinear r (E i) →* _) (adelicTameLinearLevel O S r i) (J i) := by
  intro g hg
  by_cases hi : i ∈ S
  · rw [hJ i hi]
    exact determinantEmbedding_mem_integral (O i) (by simpa [adelicTameLinearLevel, hi] using hg)
  · have hg' : g = 1 := by simpa [adelicTameLinearLevel, hi] using hg
    rw [hg', map_one]
    exact one_mem _

variable {A : Type u} [CommGroup A] (H : ∀ i, (E i)ˣ →* (E i)ˣ →* A)
  (hH : ∀ i ∈ S, ∀ a ∈ (O i).toSubmonoid.units, ∀ b ∈ (O i).toSubmonoid.units, H i a b = 1)

include hH in
/-- The determinant pairing is trivial on the chosen linear levels. -/
theorem adelicTameLinearLevel_det_eq_one (i : ι) (g h : adelicTameLinearLevel O S r i) :
    H i (GeneralLinear.determinant g.val) (GeneralLinear.determinant h.val) = 1 := by
  by_cases hi : i ∈ S
  · apply hH i hi _ (determinant_mem_unitSubgroup (O i) ?_) _ (determinant_mem_unitSubgroup (O i) ?_)
    · simpa [adelicTameLinearLevel, hi] using g.property
    · simpa [adelicTameLinearLevel, hi] using h.property
  · have hg : g.val = 1 := by simpa [adelicTameLinearLevel, hi] using g.property
    rw [hg, map_one, map_one]
    rfl

end Levels

section Rational

variable {ι : Type v} {F A : Type u} {E : ι → Type u} [Field F] [CommGroup A] [∀ i, Field (E i)] {r : ℕ}
  (O : ∀ i, Subring (E i)) (diagonal : F →+* (Πʳ i, [E i, O i]))
  (S : Set ι) (hS : ∀ᶠ i in cofinite, i ∈ S)
  {J : ∀ i, Subgroup (SpecialLinearGroup (Fin (r + 1)) (E i))}
  (hJ : ∀ i ∈ S, J i = integralSpecialLinear (r + 1) (O i))
  (H : ∀ i, (E i)ˣ →* (E i)ˣ →* A)
  (hH : ∀ i ∈ S, ∀ a ∈ (O i).toSubmonoid.units, ∀ b ∈ (O i).toSubmonoid.units, H i a b = 1)
  (c : ℤ)
  (hc : ∀ i, (typeASteinbergProjection r (E i)).ker ≤ Subgroup.center (TypeASteinbergGroup r (E i)))
  (ρ : ∀ i, (typeASteinbergProjection r (E i)).ker →* A)
  (s : ∀ i, J i →* (steinbergPushoutCocycle (r := r) (F := E i) (A := A) (hc i) (ρ i)).Extension)
  (hs : ∀ i (x : J i), (s i x).right = x.val)

/-- The adelic linear cocycle with twist exponent `c + 1`: at each place the direct determinant
pullback of the Steinberg pushout cocycle along `ρ i`, normalized on the level by the coboundary
of the coefficient coordinate of `s i`, times the determinant pairing `H i` to the power `c + 1`.
The kernel maps `ρ i` and the pairings `H i` are independent here. When the `H i` are the
Hilbert symbols and the pushout along `ρ i` represents the corresponding extension of `SL`, each
local cocycle represents the local extension with Kazhdan–Patterson parameter `c` (the direct
pullback then has parameter `-1`). Identifying the assembled extension with the global one of
Kazhdan–Patterson §0.2 further needs the fields to be the completions of one global field and the
levels and their lifts to be the integral levels and canonical lifts at almost every place. -/
noncomputable def steinbergAdelicKPCocycleData : RestrictedProductCocycleData (adelicTameLinearLevel O S r) A :=
  adelicKPCocycleData (mapsTo_adelicTameLinearLevel O S hJ) (steinbergAdelicLevelData hc ρ s hs)
    H c (adelicTameLinearLevel_det_eq_one O S H hH)

variable (e : ℕ) (he : (e : F) ≠ 0) (hA : ∀ a : A, a ^ e = 1)
  (hcoeff : ∀ i (α : TypeARoot (r + 1)) (a b : (E i)ˣ), ρ i (typeASteinbergDefect α a b) = (H i a b)⁻¹)
  (hrec : ∀ a b : Fˣ, (∏ᶠ i, H i (Units.map (adeleDiagonalAt O diagonal i).toMonoidHom a)
    (Units.map (adeleDiagonalAt O diagonal i).toMonoidHom b)) = 1)
  (hTor : Function.Injective (typeATorusQuotientProjection r F))

/-- The rational lift to the determinant-twisted adelic cover assembled from the local pushouts. -/
noncomputable def steinbergAdelicKPRationalSplitting : GeneralLinear r F →*
    (steinbergAdelicKPCocycleData O S hJ H hH c hc ρ s hs).cocycle.Extension :=
  let hlevel := hS.mono hJ
  let lift := steinbergAdelicIntegralRationalLift hc ρ s hs O diagonal e he hA hlevel H hcoeff hrec hTor
  adelicKPRationalSplitting O diagonal (eventually_le_adelicTameLinearLevel O S hS)
    (mapsTo_adelicTameLinearLevel O S hJ) (steinbergAdelicLevelData hc ρ s hs)
    H c (adelicTameLinearLevel_det_eq_one O S H hH) lift
    (steinbergAdelicIntegralRationalLift_right_apply hc ρ s hs O diagonal e he hA hlevel H hcoeff hrec hTor)
    hrec

@[simp]
theorem steinbergAdelicKPRationalSplitting_right (g : GeneralLinear r F) :
    (steinbergAdelicKPRationalSplitting O diagonal S hS hJ H hH c hc ρ s hs e he hA hcoeff hrec hTor g).right =
      adelicLinearDiagonal O diagonal (eventually_le_adelicTameLinearLevel O S hS) g := rfl

end Rational

end Langlands.KazhdanPatterson
