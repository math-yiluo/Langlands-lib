import Langlands.Covering.BrylinskiDeligne.TypeAHigherRankSteinbergPresentationProof
import Langlands.Covering.KazhdanPatterson.KPSegmentAlignment
import Langlands.Covering.KazhdanPatterson.KPSteinbergLeviComparison
import Langlands.KTheory.HilbertNormResidueLocalLawsProof

/-! # Uniqueness of the reducibility exponent for the Kazhdan–Patterson covers -/

noncomputable section

namespace Langlands.KazhdanPatterson

open Covering.BrylinskiDeligne (TorusDefectQuotient)
open GaloisCohomology (UnitsModPow mem_unitsPow)

attribute [local instance] trivialCoefficientAction

universe u

/-- The torus-defect quotient of the type `A` Steinberg group maps injectively to the special
linear group in every rank. -/
theorem typeATorusQuotientProjection_injective (F : Type u) [Field F] (r : ℕ) :
    Function.Injective (typeATorusQuotientProjection r F) := by
  rcases Nat.lt_or_ge r 2 with hr | hr
  · have h : r = 0 ∨ r = 1 := by omega
    rcases h with rfl | rfl
    · intro x y _
      have hx (z : TorusDefectQuotient F (typeASteinbergData 0)) : z = 1 := by
        apply Subgroup.mem_bot.mp
        apply PresentedGroup.generated_by
        rintro ⟨α, t⟩
        exact (α.property (Fin.ext (by
          have hi := α.val.1.isLt
          have hj := α.val.2.isLt
          omega))).elim
      exact (hx x).trans (hx y).symm
    · exact (Covering.BrylinskiDeligne.typeARankOneSteinbergPresentation F).1
  · exact (Covering.BrylinskiDeligne.typeAHigherRankSteinbergPresentation F r hr).1

section BlockComparison

variable {F A : Type u} [Field F] [CommGroup A] {n : ℕ}
  (hn : (n : F) ≠ 0) (hA : ∀ a : A, a ^ n = 1) (H : Fˣ →* Fˣ →* A) (c : ℤ)
  (hc : ∀ r, (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
  (ψ : ∀ r, (typeASteinbergProjection r F).ker →* A)
  (hψ : ∀ r α x y, ψ r (typeASteinbergDefect α x y) = H⁻¹ x y)
  (hskew : ∀ x y, H y x = (H x y)⁻¹)

/-- For the family of Steinberg cocycles twisted by the parameter `c`, the covered Levi of every
block shape compares with the block cocycle by a map of extensions with cochain one. -/
def kpSteinbergBlockMapData {r : ℕ} (hr : 0 < r) (B : GeneralLinear.BlockShape r) :
    NormalizedTwoCocycle.MapData
      (blockLeviCocycle B (fun i => steinbergKPCocycle (hc (B.size i)) (ψ (B.size i)) n hn hA H 0)
        H c)
      ((steinbergKPCocycle (hc r) (ψ r) n hn hA H 0).pointwiseMul (determinantTwist H c))
      (MonoidHom.id A) (B.leviEmbedding F) :=
  kpSteinbergLeviMapData hn hA H c hc ψ hψ hskew hr B
    fun i => typeATorusQuotientProjection_injective F (B.size i)

end BlockComparison

/-- For either sign convention of the Hilbert symbol, the pairing is skew-symmetric. -/
theorem hilbertParameter_skew {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
    (hζ : (primitiveRoots n F).Nonempty) {H : Fˣ →* Fˣ →* rootsOfUnity n F}
    (hH : H = KTheory.hilbertNormResiduePairing hζ ∨
      H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) (a b : Fˣ) :
    H b a = (H a b)⁻¹ := by
  let s := KTheory.hilbertNormResiduePairing hζ
  have hskew (a b : Fˣ) : s b a = (s a b)⁻¹ :=
    eq_inv_of_mul_eq_one_right (KTheory.hilbertNormResidue_mul_swap hζ a b)
  rcases hH with rfl | rfl
  · exact hskew a b
  · change (s b a)⁻¹ = ((s a b)⁻¹)⁻¹
    rw [hskew]

/-- For either sign convention of the Hilbert symbol, an element pairs trivially with every
element exactly when it is an `n`th power. -/
theorem hilbertParameter_radical {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
    (hζ : (primitiveRoots n F).Nonempty) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    {H : Fˣ →* Fˣ →* rootsOfUnity n F}
    (hH : H = KTheory.hilbertNormResiduePairing hζ ∨
      H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) (a : Fˣ) :
    (∀ b, H a b = 1) ↔ ∃ w : Fˣ, w ^ n = a := by
  let s := KTheory.hilbertNormResiduePairing hζ
  have hrad : (∀ b, s a b = 1) ↔ ∃ w : Fˣ, w ^ n = a := by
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
  · exact hrad
  · simpa only [s, MonoidHom.inv_apply, inv_eq_one] using hrad

/-- Kaplan, Lapid and Zou, Proposition 6.10(2), for the Kazhdan–Patterson covers with parameter
`c` built from the Steinberg cocycles and either sign of the Hilbert symbol: an irreducible
genuine representation of positive rank has at most one positive reducibility exponent. -/
theorem kpSteinbergReducibilityExponentUnique {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
    (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
    (hH : H = KTheory.hilbertNormResiduePairing hζ ∨
      H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) (c : ℤ)
    (hc : ∀ s, (typeASteinbergProjection s F).ker ≤ Subgroup.center (TypeASteinbergGroup s F))
    (ψ : ∀ s, (typeASteinbergProjection s F).ker →* rootsOfUnity n F)
    (hψ : ∀ s α x y, ψ s (typeASteinbergDefect α x y) = H⁻¹ x y)
    (D : ∀ s, LocalSplitData (NormalizedTwoCocycle.Extension.projection
      ((steinbergKPCocycle (hc s) (ψ s) n hn hA H 0).pointwiseMul (determinantTwist H c))))
    (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) :
    KPReducibilityExponentUnique hn hA (fun s => steinbergKPCocycle (hc s) (ψ s) n hn hA H 0)
      H c D ε := by
  intro r hr V s t hV hs ht
  have hskew := hilbertParameter_skew hζ hH
  refine kpReducibilityExponentUnique_of_leviComparison (hn := hn) (hA := hA) (D := D) (ε := ε)
    hskew (hilbertParameter_radical hζ hA hH)
    (kpSteinbergFamily_diagonal hn hA H c hc ψ hψ hskew) (fun q hq => ?_) hr hV hs ht
  exact ⟨kpSteinbergBlockMapData hn hA H c hc ψ hψ hskew (by omega) _⟩

end Langlands.KazhdanPatterson
