import Langlands.ClassFieldTheory.Local.GaloisNormOrder
import Langlands.ClassFieldTheory.Local.FiniteUnramifiedLocalField
import Langlands.GaloisCohomology.Local.Arithmetic.PrincipalUnitsIndex

/-!
# Subgroups of the units of a separable quadratic extension of a local field

Let `F` be a nonarchimedean local field with residue field of characteristic `p` and `q`
elements, and `E/F` a separable quadratic extension, with no topology or valuation chosen on `E`.
The group `normIntegerUnits F E` of the `z ∈ Eˣ` whose norm `N_{E/F}(z)` is a unit of `𝒪[F]` is
the unit group of the valuation ring of `E` (for the spectral local-field structure on `E`).
A subgroup `H` of `Eˣ` with `[U : H ∩ U]` prime to `p` and no nontrivial element of order prime
to `p` has `[U : H ∩ U] = q² - 1` if `v_F(N z)` is even for every `z ∈ Eˣ` (`E/F` unramified),
and `[U : H ∩ U] = q - 1` if `v_F(N z)` is odd for some `z ∈ Eˣ` (`E/F` ramified).
-/

noncomputable section

open ValuativeRel IsLocalRing Langlands.LocalField Langlands.GaloisCohomology.Local

namespace Langlands.ClassFieldTheory.Local

universe u

section Range

variable {K : Type u} [Field K] [ValuativeRel K] [TopologicalSpace K]
  [IsNonarchimedeanLocalField K]

/-- A unit of `K` comes from a unit of `𝒪[K]` if and only if its normalized order is zero. -/
theorem mem_range_integerUnitsMap_iff (x : Kˣ) :
    x ∈ (integerUnitsMap K).range ↔ normalizedUnitOrder K (.ofMul x) = 0 := by
  rw [normalizedUnitOrder_eq_zero_iff]
  constructor
  · rintro ⟨w, rfl⟩
    exact valuation_integerUnitsMap w
  · intro hx
    exact ⟨integerUnitOfValuationEqOne x hx, Units.ext rfl⟩

end Range

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  (E : Type u) [Field E] [Algebra F E]

/-- The units of `E` whose norm to `F` is a unit of `𝒪[F]`. -/
def normIntegerUnits : Subgroup Eˣ :=
  (integerUnitsMap F).range.comap (Units.map (Algebra.norm F : E →* F))

theorem mem_normIntegerUnits_iff (z : Eˣ) :
    z ∈ normIntegerUnits F E ↔
      normalizedUnitOrder F (.ofMul (Units.map (Algebra.norm F : E →* F) z)) = 0 :=
  mem_range_integerUnitsMap_iff _

variable [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]

/-- **Subgroups of the norm units without torsion prime to `p`.** Let `p` be the residue
characteristic of `F`, `q = #𝓀[F]` and `U = normIntegerUnits F E`. A subgroup `H` of `Eˣ` such
that `p` does not divide `[U : H ∩ U]` and `H` has no nontrivial element of order prime to `p`
has `[U : H ∩ U] = q² - 1` if `v_F(N z)` is even for every `z ∈ Eˣ`, and `q - 1` if `v_F(N z)` is
odd for some `z ∈ Eˣ`. -/
theorem relIndex_normIntegerUnits_of_noTorsion {p : ℕ} (hp : p.Prime) (hpF : (p : 𝓀[F]) = 0)
    (H : Subgroup Eˣ) (hidx : ¬ p ∣ H.relIndex (normIntegerUnits F E))
    (htor : ∀ x ∈ H, ∀ m : ℕ, m.Coprime p → x ^ m = 1 → x = 1) :
    ((∀ z : Eˣ, Even (normalizedUnitOrder F (.ofMul (Units.map (Algebra.norm F : E →* F) z)))) →
        H.relIndex (normIntegerUnits F E) = Nat.card 𝓀[F] ^ 2 - 1) ∧
      ((∃ z : Eˣ, Odd (normalizedUnitOrder F (.ofMul (Units.map (Algebra.norm F : E →* F) z)))) →
        H.relIndex (normIntegerUnits F E) = Nat.card 𝓀[F] - 1) := by
  have : FiniteDimensional F E :=
    .of_finrank_pos (by rw [Algebra.IsQuadraticExtension.finrank_eq_two F E]; decide)
  let := FiniteExtension.normedField F E
  let := FiniteExtension.valuativeRel F E
  let := FiniteExtension.isLocalField F E
  let := spectralFiniteExtension_valuativeExtension F E
  have hcont := spectralFiniteExtension_algebraMap_continuous F E
  have hU : normIntegerUnits F E = (integerUnitsMap E).range := by
    ext z
    rw [mem_normIntegerUnits_iff, mem_range_integerUnitsMap_iff,
      normalizedUnitOrder_norm_eq_zero_iff]
  have hidx' : (H.comap (integerUnitsMap E)).index = H.relIndex (normIntegerUnits F E) := by
    rw [hU, Subgroup.index_comap]
  have htor' : ∀ x ∈ H.comap (integerUnitsMap E), ∀ m : ℕ, m.Coprime p → x ^ m = 1 →
      x = 1 := by
    intro x hx m hm hxm
    apply integerUnitsMap_injective
    rw [map_one]
    exact htor _ hx m hm (by rw [← map_pow, hxm, map_one])
  have hcard := index_eq_card_residueField_sub_one_of_noTorsion hp
    (natCast_residueField_eq_zero (L := E) hpF) _ (hidx' ▸ hidx) htor'
  rw [hidx'] at hcard
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [hcard, card_residueField_of_even hcont h]
  · rw [hcard, card_residueField_of_odd hcont h]

end Langlands.ClassFieldTheory.Local
