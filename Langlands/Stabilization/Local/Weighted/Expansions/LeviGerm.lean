import Langlands.Stabilization.Local.Weighted.Expansions.LeviRootRestriction
import Langlands.Stabilization.Local.Weighted.Expansions.RationalSpace

/-! # Restriction of logarithmic germs to the intermediate split torus -/

noncomputable section
open Classical Filter Langlands.Endoscopy.Weighted.LogGerm

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u v

/-- The restriction maps are specified on the logarithmic subspaces.
Their extensions to the ambient germ spaces need not be canonical. -/
def LeviGermStatement : Prop :=
  ∀ (E : Type u) [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    (I K : Type) [Fintype I] [Fintype K] (D : LeviRootRestriction E I K)
    (L : Submodule ℝ E), L ∈ D.levis →
    ∀ (F : Type v) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F] [CharZero F] (N : ℕ), 0 < N →
    let S := D.lower L
    let r := integralPull D.M
    let T := S.image r
    ∃ Q R : Germ (atOne F K) ℂ →ₗ[ℂ] Germ (atOne F I) ℂ,
      (∀ f ∈ logSpan F S, Q (germ F K f) = germ F I (f ∘ torusMap D.M)) ∧
      (∀ J b, R (germ F K (rationalClassSum F N S D.n J b)) =
        germ F I (rationalClassSum F N S D.n J b ∘ torusMap D.M)) ∧
      ∀ J ∈ classes S D.n,
        (U F S D.n J).map Q = U F T D.n (J.map r) ∧
        (rationalU F N S D.n J).map R = rationalU F N T D.n (J.map r) ∧
        U F T D.n (J.map r) ≤ U F D.T D.n (J.map r) ∧
        rationalU F N T D.n (J.map r) ≤ rationalU F N D.T D.n (J.map r)

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.LeviGermStatement
