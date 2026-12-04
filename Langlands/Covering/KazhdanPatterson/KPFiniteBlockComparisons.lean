import Langlands.Covering.KazhdanPatterson.BLSBlockFormulaProof
import Langlands.KTheory.HilbertNormResidueLocalLawsProof

/-! # Block comparisons for the finite-coefficient Kazhdan–Patterson family -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open GeneralLinear.Iwasawa (diagonalUnits)
open GaloisCohomology (UnitsModPow mem_unitsPow)

universe u

attribute [local instance] trivialCoefficientAction

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n F).Nonempty) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)

include hH in
/-- Both conventions for the Hilbert pairing satisfy the same skew law. -/
theorem kpHilbertPairing_skew (a b : Fˣ) : H b a = (H a b)⁻¹ := by
  have h : KTheory.hilbertNormResiduePairing hζ b a =
      (KTheory.hilbertNormResiduePairing hζ a b)⁻¹ :=
    eq_inv_of_mul_eq_one_right (KTheory.hilbertNormResidue_mul_swap hζ a b)
  rcases hH with rfl | rfl
  · exact h
  · exact congrArg Inv.inv h

include hH in
/-- The left radical in either convention is the subgroup of `n`-th powers. -/
theorem kpHilbertPairing_radical (a : Fˣ) : (∀ b, H a b = 1) ↔ ∃ z, z ^ n = a := by
  let symbol := KTheory.hilbertNormResiduePairing hζ
  let q := KTheory.pairingOnUnitPowerQuotient n symbol
  have hp : Function.Injective q := (KTheory.hilbertNormResidue_localLaws hζ).2.1
  have h : (∀ b, symbol a b = 1) ↔ ∃ z, z ^ n = a := by
    constructor
    · intro ha
      have he : q (a : UnitsModPow F n) = q 1 := by
        apply MonoidHom.ext
        intro b
        induction b using QuotientGroup.induction_on with
        | H b =>
          simp only [map_one, MonoidHom.one_apply]
          exact ha b
      exact mem_unitsPow.mp ((QuotientGroup.eq_one_iff _).mp (hp he))
    · rintro ⟨z, rfl⟩ b
      rw [map_pow, MonoidHom.pow_apply]
      exact Subtype.ext (symbol z b).property
  rcases hH with rfl | rfl
  · exact h
  · simpa only [symbol, MonoidHom.inv_apply, inv_eq_one] using h

variable (hn : (n : F) ≠ 0) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (c : ℤ)
  (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
  (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F)
  (hψ : ∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y)

local notation "K" => fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0
local notation "G" => fun s => CentralTwoCocycle.pointwiseMul ((K) s) (determinantTwist H c)

include hH hψ in
/-- The torus calculation for the cocycle obtained by twisting the
parameter-zero member of the cover family. -/
theorem kpHilbertFamily_diag (s : ℕ) (t v : Fin s → Fˣ) :
    ((G) s) (diagonalUnits t, diagonalUnits v) = torusPairing H c t v := by
  have hskew (x y : Fˣ) : H⁻¹ x y * H⁻¹ y x = 1 := by
    simp only [MonoidHom.inv_apply]
    rw [kpHilbertPairing_skew hζ H hH x y, inv_inv, inv_mul_cancel]
  have hEq : ((G) s) (diagonalUnits t, diagonalUnits v) =
      steinbergKPCocycle (hc s) (ψ s) n hn hA H c (diagonalUnits t, diagonalUnits v) := by
    simp only [steinbergKPCocycle, powerBruhatKPCocycle_apply,
      CentralTwoCocycle.pointwiseMul_apply, determinantTwist_apply, zpow_zero, mul_one]
  rw [hEq]
  exact steinbergKPCocycle_diagonal (hc s) (ψ s) n hn hA H c
    (fun i x y => hψ s (TypeARoot.simple i) x y) hskew t v

include hH hψ in
/-- The block formula supplies a comparison in every positive ambient rank
with comparison cochain identically one. -/
def kpHilbertFamilyBlockMapData {s : ℕ} (hs : 0 < s) (B : BlockShape s) :
    NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => (K) (B.size i)) H c)
      ((G) s) (MonoidHom.id _) (B.leviEmbedding F) := by
  have hskew (x y : Fˣ) : H x y * H y x = 1 := by
    rw [kpHilbertPairing_skew hζ H hH x y, mul_inv_cancel]
  exact blsBlockMapData_of_finiteCoefficients hs B (fun i => hc (B.size i)) (hc s)
    (fun i => ψ (B.size i)) (ψ s) n hn hA H c hskew
    (fun i => hψ (B.size i)) (hψ s)

include hH hψ in
@[simp]
theorem kpHilbertFamilyBlockMapData_cochain {s : ℕ} (hs : 0 < s) (B : BlockShape s)
    (g : B.Levi F) :
    (kpHilbertFamilyBlockMapData hζ H hH hn hA c hc ψ hψ hs B).cochain g = 1 := rfl

end Langlands.KazhdanPatterson
