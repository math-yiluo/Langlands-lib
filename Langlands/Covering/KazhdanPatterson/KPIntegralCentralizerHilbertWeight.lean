import Langlands.Covering.KazhdanPatterson.KPIntegralCentralizerWeight
import Langlands.Covering.KazhdanPatterson.KPCoprimePowerStarSign
import Langlands.KTheory.HilbertNormResidueNormProof
import Langlands.KTheory.NumberFieldHilbertSymbol

/-! # The unramified Hilbert character in the integral orbital integrand -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape determinant)
open GeneralLinear.Iwasawa (diagonalUnits IsUniformizingElement)
open LocalClassField (normUnits normSubgroup)
open ClassFieldTheory.Local.KummerNorm (radicalField)
open NormalizedTwoCocycle.Extension (projection)
open ValuativeRel KTheory

attribute [local instance] trivialCoefficientAction

variable {F E : Type*} [Field F] [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [Algebra F E] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n F).Nonempty) (hζE : (primitiveRoots n E).Nonempty)

/-- The inverse of the Hilbert character with first entry `θ`, with its coefficients
transported back to the base field. The power `k` specifies the convention for the pairing. -/
def kpIntegralHilbertWeight (k : ℤ) (θ : Eˣ) : Eˣ →* rootsOfUnity n F :=
  (((rootsOfUnityEquivOfRingHom (algebraMap F E) hζ).symm.toMonoidHom).comp
    (hilbertNormResiduePairing hζE θ ^ k))⁻¹

/-- Either orientation of the Hilbert symbol gives the norm kernel required for
cyclic induction from the radical field. -/
theorem kpIntegralHilbertWeight_ker (k : ℤ) (hk : k = 1 ∨ k = -1) (θ : Eˣ) :
    (kpIntegralHilbertWeight hζ hζE k θ).ker =
      normSubgroup E (radicalField E n (θ : E)) := by
  ext b
  let e := (rootsOfUnityEquivOfRingHom (algebraMap F E) hζ).symm
  change (e.toMonoidHom (hilbertNormResidue hζE θ b ^ k))⁻¹ = 1 ↔
    b ∈ normSubgroup E (radicalField E n (θ : E))
  rw [inv_eq_one, map_eq_one_iff e.toMonoidHom e.injective,
    mul_eq_one_iff_eq_inv.mp (hilbertNormResidue_mul_swap hζE θ b)]
  rcases hk with rfl | rfl <;>
    simpa only [zpow_one, zpow_neg_one, inv_eq_one, inv_inv] using
      hilbertNormResidue_eq_one_iff_mem_normSubgroup hζE b θ

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [FiniteDimensional F E] [Algebra.IsSeparable F E]
  [Valuation.HasExtension (valuation F) (valuation E)]

private theorem hilbertNormResidue_transport_norm (θ : Eˣ) (b : Fˣ) :
    (rootsOfUnityEquivOfRingHom (algebraMap F E) hζ).symm
        (hilbertNormResidue hζE θ (Units.map (algebraMap F E).toMonoidHom b)) =
      hilbertNormResidue hζ (normUnits F E θ) b := by
  apply (rootsOfUnityEquivOfRingHom (algebraMap F E) hζ).injective
  rw [MulEquiv.apply_symm_apply]
  apply Subtype.ext
  apply Units.ext
  rw [coe_rootsOfUnityEquivOfRingHom_apply]
  exact hilbertNormResidueNorm F E n hζ hζE θ b

variable {r m : ℕ} (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (c k : ℤ)

local notation "H" => (hilbertNormResiduePairing hζ) ^ k

/-- In an integral chart of a centralizer factor, computed on a uniformizer inherited
from the base and transferred by the norm, the commutator is the inverse Hilbert
character of the scalar eigenvalue evaluated on the relative determinant. -/
theorem kpIntegralCentralizerWeight_hilbert_of_blockScalar_uniformizer
    (hσ : ∀ t u : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u)
    (hnF : (n : F) ≠ 0) (hnE : valuation E (n : E) = 1)
    (D : LocalSplitData (projection σ)) (s : GeneralLinear r F) (hs : s ∈ D.base)
    (ρ : GeneralLinear m E →* Subgroup.centralizer ({s ^ n} : Set (GeneralLinear r F)))
    (i : Fin m) (ϖ : Fˣ)
    (hϖ : IsUniformizingElement (valuation E) (Units.map (algebraMap F E).toMonoidHom ϖ))
    (hunit : ∀ u : Eˣ, valuation E (u : E) = 1 →
      (ρ (diagonalUnits (Pi.mulSingle i u)) : GeneralLinear r F) ∈ D.base)
    (θ : Eˣ) (hθ : valuation E (θ : E) = 1)
    (B : BlockShape r) (z : B.Levi F) (j : Fin B.length) (a : GeneralLinear r F)
    (hz : a * (s ^ n) * a⁻¹ = B.leviEmbedding F z)
    (hdet : determinant (z j) = normUnits F E θ)
    (ht : a * (ρ (diagonalUnits (Pi.mulSingle i (Units.map (algebraMap F E).toMonoidHom ϖ))) :
        GeneralLinear r F) * a⁻¹ = B.blockScalar F (Pi.mulSingle j ϖ)) :
    HasKPIntegralCentralizerWeight σ s ρ (kpIntegralHilbertWeight hζ hζE k θ) := by
  have hskew (x y : Fˣ) : H y x = (H x y)⁻¹ := by
    change hilbertNormResidue hζ y x ^ k = (hilbertNormResidue hζ x y ^ k)⁻¹
    rw [mul_eq_one_iff_eq_inv.mp (hilbertNormResidue_mul_swap hζ y x), inv_zpow]
  have hnE' : (n : E) ≠ 0 := fun h => by rw [h, map_zero] at hnE; exact zero_ne_one hnE
  have hexp (b : rootsOfUnity n F) : b ^ n = 1 := Subtype.ext b.property
  refine kpIntegralCentralizerWeight_of_blockScalar_uniformizer σ H c hσ hskew hnF hnE'
    hexp D s hs ρ i hϖ hunit B z (Pi.mulSingle j ϖ) a hz ht _ ?_ ?_
  · intro u hu
    change ((rootsOfUnityEquivOfRingHom (algebraMap F E) hζ).symm
      (hilbertNormResidue hζE θ u ^ k))⁻¹ = 1
    rw [hilbertNormResidue_eq_one_of_valuation_eq_one hnE hζE hθ hu, one_zpow, map_one, inv_one]
  · change ((rootsOfUnityEquivOfRingHom (algebraMap F E) hζ).symm
        (hilbertNormResidue hζE θ (Units.map (algebraMap F E).toMonoidHom ϖ) ^ k))⁻¹ =
      (∏ b, H (determinant (z b)) ((Pi.mulSingle j ϖ : Fin B.length → Fˣ) b))⁻¹
    rw [map_zpow, hilbertNormResidue_transport_norm hζ hζE, Finset.prod_eq_single j]
    · rw [Pi.mulSingle_eq_same, hdet]
      rfl
    · intro b _ hb
      rw [Pi.mulSingle_eq_of_ne hb, map_one]
    · simp

end Langlands.KazhdanPatterson
