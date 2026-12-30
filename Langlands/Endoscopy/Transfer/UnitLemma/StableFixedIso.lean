import Langlands.Endoscopy.Weighted.PrimeToFixed
import Langlands.GroupScheme.GaloisPointRational
import Langlands.GroupScheme.Reductive.QuasiSplit

/-! # Quasi-split fixed groups under stable conjugacy -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Transfer.UnitLemma

open GroupScheme Weighted GaloisPointComparison

universe u

/-- The inner-form step in Waldspurger §5.3(iv) over a finite
Galois field of definition of the transporter. -/
def StableFixedIsoStatement : Prop :=
  ∀ {F K : Type u} [Field F] [Field K] [Algebra F K] [FiniteDimensional F K] [IsGalois F K]
    {H D E : GroupScheme (Spec (CommRingCat.of F))} {α β : Aut H}
    {i : D ⟶ H} {j : E ⟶ H}, IsConnectedFixed α i → IsConnectedFixed β j →
    IsQuasiSplit D → IsQuasiSplit E →
    let B := GroupScheme.baseChange (algebraBaseMap F K)
    ∀ x : rationalPoints (B.obj H),
      B.map α.asIso.hom ≫ ((B.obj H).innerIso x).hom =
        ((B.obj H).innerIso x).hom ≫ B.map β.asIso.hom →
      (∀ σ : K ≃ₐ[F] K, x⁻¹ * rationalConjugate F K H σ x ∈ (rationalPoints.map (B.map i)).range) →
      Nonempty (D ≅ E)

end Langlands.Endoscopy.Transfer.UnitLemma
