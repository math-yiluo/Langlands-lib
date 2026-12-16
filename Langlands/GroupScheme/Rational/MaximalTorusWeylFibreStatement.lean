import Langlands.GroupScheme.Rational.LocalTorusH1FinitenessStatement
import Langlands.GroupScheme.Rational.MaximalTorusTransporterDescentStatement
import Langlands.GroupScheme.Rational.TorusTransporterWeylCocycle

/-! # Rational conjugacy in one realized Weyl cocycle fibre -/

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme.GaloisPointComparison

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000

namespace Langlands.GroupScheme

/-- The maximal tori transported with a fixed pointwise Weyl cocycle have
finitely many rational conjugacy classes if the representative torus has
finite first cohomology and cohomologous transporters descend. -/
def MaximalTorusWeylFibreStatement : Prop :=
  MaximalTorusTransporterDescentStatement.{u} →
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [CharZero F] [IsAlgClosure F K]
    (G : GroupScheme (Spec (CommRingCat.of F))), IsConnectedReductive G →
    ∀ (T S₀ : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G) (j₀ : S₀.toGrp ⟶ G),
    IsMaximalTorus i → IsMaximalTorus j₀ →
    let b := algebraBaseMap F K
    let Gk := (GroupScheme.baseChange b).obj G
    let Tk := (CommGroupScheme.baseChange b).obj T
    let ik := (GroupScheme.baseChange b).map i
    ∀ (h : rationalPoints Gk) (e₀ : Tk ≅ (CommGroupScheme.baseChange b).obj S₀)
      (hh : ik ≫ (Gk.innerIso h).hom = CommGroupScheme.groupHom e₀.hom ≫
        (GroupScheme.baseChange b).map j₀),
    HasFiniteGaloisH1 F K S₀.toGrp →
    ∃ (n : ℕ) (S : Fin n → CommGroupScheme (Spec (CommRingCat.of F)))
        (j : ∀ a, (S a).toGrp ⟶ G),
      (∀ a, IsMaximalTorus (j a)) ∧
      ∀ (U : CommGroupScheme (Spec (CommRingCat.of F))) (k : U.toGrp ⟶ G),
        IsMaximalTorus k →
        ∀ (g : rationalPoints Gk) (e : Tk ≅ (CommGroupScheme.baseChange b).obj U)
          (hg : ik ≫ (Gk.innerIso g).hom = CommGroupScheme.groupHom e.hom ≫
            (GroupScheme.baseChange b).map k),
          (∀ σ, torusTransporterWeylCocycle F K i k hg σ =
            torusTransporterWeylCocycle F K i j₀ hh σ) → ∃ a, SubgroupConjugate k (j a)

end Langlands.GroupScheme
