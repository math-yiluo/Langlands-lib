import Langlands.Covering.KazhdanPatterson.KPMetaplecticTensorProductStatement
import Langlands.Covering.KazhdanPatterson.KPTensorExistence
import Langlands.Covering.KazhdanPatterson.KPTensorUniqueness
import Langlands.KTheory.HilbertNormResidueLocalLawsProof

/-! # The metaplectic tensor product for Kazhdan–Patterson covers -/

namespace Langlands.KazhdanPatterson

open GaloisCohomology (UnitsModPow mem_unitsPow)
open GeneralLinear.Iwasawa (diagonalUnits)

universe u

attribute [local instance] trivialCoefficientAction

/-- In both conventions for the Hilbert symbol, skew symmetry holds and the left radical is
the subgroup of `n`-th powers. -/
private theorem hilbertPairing_skew_and_radical {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
    (hζ : (primitiveRoots n F).Nonempty) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (H : Fˣ →* Fˣ →* rootsOfUnity n F)
    (hH : H = KTheory.hilbertNormResiduePairing hζ ∨
      H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) :
    (∀ a b, H b a = (H a b)⁻¹) ∧ (∀ a : Fˣ, (∀ b, H a b = 1) ↔ ∃ w : Fˣ, w ^ n = a) := by
  let s := KTheory.hilbertNormResiduePairing hζ
  have hskew (a b : Fˣ) : s b a = (s a b)⁻¹ :=
    eq_inv_of_mul_eq_one_right (KTheory.hilbertNormResidue_mul_swap hζ a b)
  have hrad (a : Fˣ) : (∀ b, s a b = 1) ↔ ∃ w : Fˣ, w ^ n = a := by
    constructor
    · intro ha
      let q := KTheory.pairingOnUnitPowerQuotient n s
      have hq : Function.Injective q := (KTheory.hilbertNormResidue_localLaws.{u} hζ).2.1
      have hqa : q (a : UnitsModPow F n) = 1 :=
        QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun b => ha b)
      exact mem_unitsPow.mp ((QuotientGroup.eq_one_iff a).mp ((map_eq_one_iff q hq).mp hqa))
    · rintro ⟨w, rfl⟩ b
      rw [map_pow, MonoidHom.pow_apply, hA]
  rcases hH with rfl | rfl
  · exact ⟨hskew, hrad⟩
  · refine ⟨fun a b => ?_, fun a => ?_⟩
    · change (s b a)⁻¹ = ((s a b)⁻¹)⁻¹
      rw [hskew]
    · simpa only [s, MonoidHom.inv_apply, inv_eq_one] using hrad a

/-- The metaplectic tensor product exists exactly for a compatible ambient central character and
is unique up to genuine smooth isomorphism. -/
theorem kpMetaplecticTensorProduct : KPMetaplecticTensorProductStatement.{u} := by
  intro F _ _ _ _ n _ hζ hn hA H hH c r B hB hc ρ hcᵢ ρᵢ hs hsᵢ σ κ m D Dᵢ ε π hπ ω
  have hr : 0 < r := hB.trans_le B.length_le
  obtain ⟨hskew, hrad⟩ := hilbertPairing_skew_and_radical hζ hA H hH
  have hskew_inv (a b : Fˣ) : H⁻¹ a b * H⁻¹ b a = 1 := by
    change (H a b)⁻¹ * (H b a)⁻¹ = 1
    rw [← hskew a b, mul_inv_cancel]
  have hσ (t v : Fin r → Fˣ) : σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v :=
    steinbergKPCocycle_diagonal hc ρ n hn hA H c (fun i => hs (TypeARoot.simple i)) hskew_inv t v
  have hτ (i : Fin B.length) (t v : Fin (B.size i) → Fˣ) :
      twistedBlockCocycle B κ H c i (diagonalUnits t, diagonalUnits v) = torusPairing H c t v := by
    have hκ : κ i (diagonalUnits t, diagonalUnits v) = torusPairing H 0 t v :=
      steinbergKPCocycle_diagonal (hcᵢ i) (ρᵢ i) n hn hA H 0
        (fun j => hsᵢ i (TypeARoot.simple j)) hskew_inv t v
    change (κ i).pointwiseMul (determinantTwist H c) (diagonalUnits t, diagonalUnits v) = _
    rw [CentralTwoCocycle.pointwiseMul_apply, hκ, determinantTwist_apply,
      determinant_diagonalUnits, determinant_diagonalUnits, diagonalDeterminant_apply,
      diagonalDeterminant_apply]
    simp only [torusPairing_apply, zpow_zero, mul_one]
  refine ⟨⟨?_, exists_isGenuineMetaplecticTensorProduct B n σ hn D ε κ H c m hA Dᵢ hB π hπ ω⟩,
    nonempty_iso_of_isGenuineMetaplecticTensorProduct B n σ hn D ε κ H c m hA Dᵢ hB π
      hr hσ hτ hskew hrad hπ ω⟩
  rintro ⟨τ, hτ⟩
  exact centralCharacterCompatible_of_isGenuineMetaplecticTensorProduct B n σ hn D ε κ H c m hA
    Dᵢ hB π hπ ω τ hτ

end Langlands.KazhdanPatterson
