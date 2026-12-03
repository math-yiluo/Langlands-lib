import Langlands.Covering.KazhdanPatterson.GenuinePrincipalSeries
import Langlands.Covering.KazhdanPatterson.KPRootPowerCharacter
import Langlands.GroupTheory.MaximalCommutativeSubgroup
import Langlands.KTheory.HilbertNormResidueLocalLawsProof

/-! # The root-character irreducibility criterion for genuine principal series -/

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

private theorem inverseSymbol_mul_swap {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
    (hζ : (primitiveRoots n F).Nonempty) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
    (hH : H = KTheory.hilbertNormResiduePairing hζ ∨
      H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) (x y : Fˣ) :
    H⁻¹ x y * H⁻¹ y x = 1 := by
  rcases hH with h | h <;> rw [h]
  · change (KTheory.hilbertNormResidue hζ x y)⁻¹ * (KTheory.hilbertNormResidue hζ y x)⁻¹ = 1
    rw [← mul_inv_rev, KTheory.hilbertNormResidue_mul_swap, inv_one]
  · simpa only [inv_inv, KTheory.hilbertNormResiduePairing_apply] using
      KTheory.hilbertNormResidue_mul_swap hζ x y

/-- Kazhdan–Patterson, Corollary I.2.8. For the parameter `c` cover with the normalized
    diagonal section, the genuine principal series induced from a continuous genuine
    character of a maximal abelian subgroup of the covered torus is irreducible if
    every positive-root character of its central restriction differs from both the
    residue-normalized absolute value and its inverse. -/
def KPPrincipalSeriesIrreducibilityStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (r n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (H : Fˣ →* Fˣ →* rootsOfUnity n F)
    (hH : H = KTheory.hilbertNormResiduePairing hζ ∨
      H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
    (c : ℤ) (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
    (ψ : (typeASteinbergProjection r F).ker →* rootsOfUnity n F)
    (hψ : ∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y),
    0 < r →
    let hA (a : rootsOfUnity n F) : a ^ n = 1 :=
      Subtype.ext ((mem_rootsOfUnity n (a : Fˣ)).mp a.property)
    let σ := steinbergKPCocycle hc ψ n hn hA H c
    let hσ (t v : Fin r → Fˣ) : σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v :=
      steinbergKPCocycle_diagonal hc ψ n hn hA H c (fun i => hψ (TypeARoot.simple i))
        (inverseSymbol_mul_swap hζ H hH) t v
    ∀ (D : LocalSplitData (projection σ)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
      (Ω : Subgroup (leviPreimage (BlockShape.singletons r) σ))
      (hΩ : GroupTheory.IsMaximalCommutative Ω) (ω' : Ω →* ℂˣ),
    letI : TopologicalSpace σ.Extension := D.topology
    let hΩι := fun a =>
      hΩ.center_le (leviPreimageCoefficientInclusion_mem_center (BlockShape.singletons r) σ a)
    let ω := ω'.comp (Subgroup.inclusion hΩ.center_le)
    Continuous ω' →
    ∀ (hω : ∀ a, ω' ⟨_, hΩι a⟩ = ε.val a),
      (∀ i j : Fin r, i < j →
        let χα := kpRootPowerCharacter σ H c n hA hσ ω i j
        χα ≠ kpAbsoluteValueCharacter F ∧ χα ≠ (kpAbsoluteValueCharacter F)⁻¹) →
      (kpGenuinePrincipalSeries σ D hn ε Ω hΩι ω' hω).obj.IsIrreducible

end Langlands.KazhdanPatterson
