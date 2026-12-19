import Langlands.Endoscopy.Weighted.IntegralFixedCoset
import Langlands.Galois.Local.SeparableUnramifiedCompletedValuation
import Langlands.GroupScheme.IntegralModel.ValuedIntegralPointDescent

/-! # Fixed hyperspecial cosets over the completed maximal unramified extension -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme CharZeroLocalField GaloisPointComparison
open LocalGalois.Separable LocalGalois.Separable.UnramifiedCompletion

universe u

/-- The fixed-coset assertion over the completion `L` of the maximal unramified extension of
`F`. Under the hypotheses of `IntegralFixedCosetStatement`, every `x ∈ G(L)` with
`x⁻¹ α(x) ∈ M(𝒪_L)` lies in `D(L) M(𝒪_L)` (Waldspurger, *L'endoscopie tordue n'est pas si
tordue*, proof of Lemma 5.7(i), step (1)). -/
def IntegralFixedCosetCompletedStatement : Prop :=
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
    let L := CompletedField F
    let jL := rationalPoints.map ((GroupScheme.baseChange (baseMap F L)).map i)
    let αL := rationalPoints.map ((GroupScheme.baseChange (baseMap F L)).map α.asIso.hom)
    ∀ x : rationalPoints (baseChanged F L G),
      x⁻¹ * αL x ∈ (M.baseChangeValued L).integralPoints →
      ∃ (d : rationalPoints (baseChanged F L D)) (k : rationalPoints (baseChanged F L G)),
        k ∈ (M.baseChangeValued L).integralPoints ∧ x = jL d * k

end Langlands.Endoscopy.Weighted
