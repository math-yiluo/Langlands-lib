import Langlands.Endoscopy.Weighted.IntegralFixed

/-! # Fixed hyperspecial cosets from the integral neutral fixed group -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme CharZeroLocalField

universe u

/-- The fixed-coset half of `IntegralFixedStatement`, given the integral half. Under the
hypotheses of `IntegralFixedStatement`, let `N` be a reductive model of the neutral fixed group
`D` that maps to `M` as a closed subgroup over `i` and whose integral points are the
`D(F)`-points of `K = M(𝒪)`. Every `x ∈ G(F)` with `x⁻¹ α(x) ∈ K` lies in `D(F) K`
(Waldspurger, *L'endoscopie tordue n'est pas si tordue*, Lemma 5.7(i)). -/
def IntegralFixedCosetStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G)
    (M : IntegralModel ↥𝒪[F] F G), IsReductive M.group →
    letI : IsAffineHom G.X.hom := hG.isAffineHom
    WaldspurgerGroupBound F G →
    ∀ (α : Aut G) (m : ℕ), 0 < m → (residueChar F).Coprime m → α ^ m = 1 →
    (∃ f : M.Hom M α.asIso.hom, IsIso f.hom) →
    ∀ (D : GroupScheme (Spec (CommRingCat.of F))) (i : D ⟶ G), IsConnectedFixed α i →
    let j := rationalPoints.map i
    ∀ (N : IntegralModel ↥𝒪[F] F D) (e : N.Hom M i),
      IsReductive N.group → IsClosedSubgroup e.hom →
      N.integralPoints = M.integralPoints.comap j →
    ∀ x : rationalPoints G, x⁻¹ * rationalPoints.map α.asIso.hom x ∈ M.integralPoints →
      ∃ (d : rationalPoints D) (k : rationalPoints G), k ∈ M.integralPoints ∧ x = j d * k

end Langlands.Endoscopy.Weighted
