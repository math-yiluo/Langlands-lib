import Langlands.Covering.KazhdanPatterson.KPGoodRegularSupportStatement
import Langlands.Covering.KazhdanPatterson.KPRegularRadical
import Langlands.Covering.KazhdanPatterson.KPFieldSymbol
import Langlands.Covering.KazhdanPatterson.KPCommutatorSystem
import Langlands.Covering.KazhdanPatterson.KPSteinbergFamilyExtension
import Langlands.KTheory.NormCompatibleSteinbergRadicalProof
import Langlands.BaseChange.CentralScalarTranslation

/-! # Good regular elements are powers up to the projected center -/

namespace Langlands.KazhdanPatterson

open GeneralLinear (scalar scalarToCenter determinant)
open NormalizedTwoCocycle.Extension (inl inl_injective projection sectionMap)
open JacquetLanglands (IsRegularSemisimple)
open scoped commutatorElement

attribute [local instance] trivialCoefficientAction

namespace KPCommutatorData

variable {F A : Type} [Field F] [CommGroup A] {H : Fˣ →* Fˣ →* A}
  (D : KPCommutatorData H) {r n : ℕ}

private theorem ratio (c : ℤ) (g y : GeneralLinear r F) :
    let G := (D.cocycle r).pointwiseMul (determinantTwist H c)
    G (g, y) / G (y, g) = D.adjusted g y * H (determinant g ^ (2 * c + 1)) (determinant y) := by
  dsimp only
  rw [adjusted, CentralTwoCocycle.pointwiseMul_apply, CentralTwoCocycle.pointwiseMul_apply,
    determinantTwist_apply, determinantTwist_apply, D.skew (determinant g) (determinant y),
    map_zpow, MonoidHom.zpow_apply, inv_zpow, two_mul, zpow_add, zpow_add, zpow_one]
  rw [mul_comm (_ ^ c * _ ^ c) (H _ _), ← mul_assoc, div_mul_cancel]
  simp only [div_eq_mul_inv, mul_inv, inv_inv]
  ac_rfl

private theorem ratio_one {G : CentralTwoCocycle (GeneralLinear r F) A} (γ : G.Extension)
    (h : IsGoodCoverElement (projection G) γ) (y : GeneralLinear r F)
    (hy : Commute (projection G γ) y) :
    G (projection G γ, y) / G (y, projection G γ) = 1 := by
  have he := commutatorElement_eq_one_iff_mul_comm.mpr (h (sectionMap G y) hy.symm).symm.eq
  rw [G.commutator_of_commute γ (sectionMap G y) hy, ← map_one (inl G)] at he
  exact inl_injective G he

private theorem support (hr : 0 < r) (hA : ∀ a : A, a ^ n = 1)
    (hfield : ∀ (E : Type) [Field E] [Algebra F E] [FiniteDimensional F E] (a : Eˣ),
      (∀ b, D.fieldPairing E a b = 1) → ∃ w : Eˣ, w ^ n = a)
    (c : ℤ) :
    let G := (D.cocycle r).pointwiseMul (determinantTwist H c)
    ∀ γ : G.Extension, IsRegularSemisimple (projection G γ) →
      IsGoodCoverElement (projection G) γ →
      ∃ (z : Subgroup.center G.Extension) (x : GeneralLinear r F),
        projection G γ = projection G z.val * x ^ n ∧ IsRegularSemisimple (x ^ n) := by
  intro G γ hreg hgood
  let g := projection G γ
  let a := determinant g ^ (2 * c + 1)
  have hrad (y : GeneralLinear r F) (hy : Commute (scalar a⁻¹ * g) y) :
      D.adjusted (scalar a⁻¹ * g) y = 1 := by
    have hs : Commute (scalar a⁻¹) y := Matrix.GeneralLinearGroup.scalar_commute _ _
    have hg : Commute g y := by simpa using hs.inv_left.mul_left hy
    rw [D.mul_left hs hg, D.scalar_left, map_inv, MonoidHom.inv_apply, inv_inv, mul_comm]
    exact (D.ratio c g y).symm.trans (ratio_one γ hgood y hg)
  have hreg' := BaseChange.isRegularSemisimple_scalar_mul hreg a⁻¹
  obtain ⟨x, hx⟩ := D.regular_root hr hfield _ hreg' hrad
  have hxg : g = scalar a * x ^ n := by rw [hx, map_inv, mul_inv_cancel_left]
  refine ⟨⟨sectionMap G (scalar a), ?_⟩, x, hxg, hx.symm ▸ hreg'⟩
  apply (G.mem_center_iff_centralCommutatorCharacter _ (scalarToCenter a).property).mpr
  intro y
  change G (scalar a, y) / G (y, scalar a) = 1
  rw [D.ratio c, D.scalar_left]
  have hd : H a (determinant y) = H (determinant (scalar a : GeneralLinear r F) ^ (2*c+1))
      (determinant y) := by
    change H (determinant g ^ (2*c+1)) (determinant y) = _
    rw [hxg, map_mul, map_pow, map_zpow, MonoidHom.zpow_apply, map_mul, MonoidHom.mul_apply,
      map_pow, MonoidHom.pow_apply, hA, mul_one, map_zpow H, MonoidHom.zpow_apply]
  rw [hd, inv_mul_cancel]

end KPCommutatorData

/-- The good regular locus projects into the product of the projected center
and the regular semisimple powers. -/
theorem kpGoodRegularSupport : KPGoodRegularSupportStatement := by
  intro F _ _ _ _ _ n _ hζ hn hA H hH r hr c hc ψ hψ
  have hskew := hilbertParameter_skew hζ hH
  have hstein (a b : Fˣ) (hab : (a : F) + (b : F) = 1) : H⁻¹ a b = 1 := by
    rw [MonoidHom.inv_apply, MonoidHom.inv_apply, kpHilbertPairing_steinberg hζ hH a b hab, inv_one]
  let D := KPCommutatorData.extend n hn hA hskew hstein ψ hψ
  have he : D.cocycle r = steinbergKPCocycle hc ψ n hn hA H 0 :=
    KPCommutatorData.extend_cocycle n hn hA hskew hstein ψ hψ hc
  dsimp only
  rw [← he]
  apply D.support hr hA
  apply KTheory.normCompatibleSteinbergRadical F n hζ (fun E _ _ _ => D.fieldSymbol E)
  · intro a ha
    apply (hilbertParameter_radical hζ hA hH a).mp
    intro b
    have hb : D.fieldPairing F a b = 1 := ha b
    rwa [D.fieldPairing_base, inv_eq_one] at hb
  · intro K E _ _ _ _ _ _ _ _ _ a b
    exact D.fieldPairing_norm a b

end Langlands.KazhdanPatterson
