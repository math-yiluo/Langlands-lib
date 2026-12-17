import Langlands.Endoscopy.Weighted.PrimeToFixed
import Langlands.GroupScheme.IntegralModel.SchematicClosure

/-! # Integral fixed groups and fixed hyperspecial cosets -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme CharZeroLocalField

universe u

/-- A tame automorphism of a reductive model has a reductive model of its
neutral fixed group by intersection. Each fixed coset of the hyperspecial group
has a representative in this neutral group. -/
def IntegralFixedStatement : Prop :=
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
    (∃ (N : IntegralModel ↥𝒪[F] F D) (e : N.Hom M i),
      IsReductive N.group ∧ IsClosedSubgroup e.hom ∧
      N.integralPoints = M.integralPoints.comap j) ∧
    ∀ x : rationalPoints G, x⁻¹ * rationalPoints.map α.asIso.hom x ∈ M.integralPoints →
      ∃ (d : rationalPoints D) (k : rationalPoints G), k ∈ M.integralPoints ∧ x = j d * k

end Langlands.Endoscopy.Weighted
