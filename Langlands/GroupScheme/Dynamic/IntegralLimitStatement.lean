import Langlands.GroupScheme.IntegralModel
import Langlands.GroupScheme.Dynamic.BaseChange

/-! # Integral points of a dynamic parabolic have integral limits -/

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.GroupScheme.Dynamic

/-- Let `R` be a domain with fraction field `K`, let `M` be an integral model over `R` of a
group scheme `G` over `K`, and let `λ` be the generic fibre, read through the supplied
identification, of a cocharacter `χ` of `M`. If an integral point `g ∈ M(R) ⊆ G(K)` has a limit
`l = lim_{t → 0} λ(t) g λ(t)⁻¹` in `G(K)`, then `l` is again an integral point. -/
def IntegralLimitStatement : Prop :=
  ∀ (R K : Type u) [CommRing R] [IsDomain R] [Field K] [Algebra R K] [IsFractionRing R K]
    (G : GroupScheme (Spec (CommRingCat.of K))) (M : IntegralModel R K G)
    (χ : (Gm (Spec (CommRingCat.of R))).toGrp ⟶ M.group)
    (lam : (Gm (Spec (CommRingCat.of K))).toGrp ⟶ G),
    baseChangeCocharacter (Spec.algebraMap R K) χ ≫ M.genericIso.hom = lam →
    ∀ g l : rationalPoints G, g ∈ M.integralPoints → HasLimit lam g l →
      l ∈ M.integralPoints

end Langlands.GroupScheme.Dynamic
