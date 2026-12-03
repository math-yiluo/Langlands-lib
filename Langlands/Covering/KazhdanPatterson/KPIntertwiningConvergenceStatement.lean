import Langlands.Covering.KazhdanPatterson.KPPrincipalSeriesIntegral
import Langlands.Covering.KazhdanPatterson.KPRootPowerCharacter
import Langlands.KTheory.HilbertNormResiduePairing

/-! # The convergence chamber of the Kazhdan–Patterson intertwining integral -/

namespace Langlands.KazhdanPatterson

open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection)
open MeasureTheory

attribute [local instance] trivialCoefficientAction

universe u

/-- Convergence and realization of the integral on a cover with the specified
    torus formula. Positivity on the inverted roots is expressed by the norm
    of the root character on a uniformizer being strictly less than one. -/
def KPIntertwiningConvergenceAtCover
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {r n : ℕ} (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hσ : ∀ t v : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v) : Prop :=
  ∀ (D : LocalSplitData (projection σ)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (P : KPPrincipalSeriesCharacter σ D ε) (w : Equiv.Perm (Fin r)) (g : σ.Extension)
    (hg : projection σ g = GeneralLinear.permutation r F w) (π : Fˣ),
    FML.ord F (π : F) = 1 →
    (∀ i j : Fin r, i < j → w j < w i →
      ‖(kpRootPowerCharacter σ H c n hA hσ P.centralCharacter i j π : ℂ)‖ < 1) →
    letI := D.topology
    let U := kpIntertwiningSubgroup σ D hn g
    letI : MeasurableSpace U := kpIntertwiningBorel σ D hn g
    ∀ (μ : Measure U), μ.IsHaarMeasure →
      ∃ I : KPPrincipalSeriesIntertwiner hn P (P.weylTwist hg),
        HasKPIntertwiningIntegral hn P hg μ I

/-- The convergence assertion in the first sentence of Kazhdan–Patterson,
    Proposition I.2.3(b), on the concrete parameter `c` cover. The resulting
    intertwiner takes the genuine normalized principal series of `P` to that
    of its Weyl pullback and realizes the specified absolutely convergent
    integral on every input. -/
def KPIntertwiningConvergenceStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (r n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (H : Fˣ →* Fˣ →* rootsOfUnity n F),
    (H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) →
    ∀ (c : ℤ) (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
      (ψ : (typeASteinbergProjection r F).ker →* rootsOfUnity n F),
    (∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y) → 0 < r →
    let hA (a : rootsOfUnity n F) : a ^ n = 1 :=
      Subtype.ext ((mem_rootsOfUnity n (a : Fˣ)).mp a.property)
    let σ := steinbergKPCocycle hc ψ n hn hA H c
    ∀ hσ, KPIntertwiningConvergenceAtCover σ H c hn hA hσ

end Langlands.KazhdanPatterson
