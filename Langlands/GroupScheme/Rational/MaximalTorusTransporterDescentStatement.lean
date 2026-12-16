import Langlands.GroupScheme.GaloisPointRational
import Langlands.GroupScheme.Rational.SubgroupConjugacy
import Langlands.GroupScheme.Torus.LatticeGalois
import Langlands.GroupScheme.Torus.Maximal
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Geometric transporters of maximal tori and rational conjugacy -/

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme.GaloisPointComparison

namespace Langlands.GroupScheme

/-- Maximal tori admit transporters over the chosen algebraic closure. If the
Galois differences of two transporters from the same torus are cohomologous
in its normalizer, their target embeddings are rationally conjugate. -/
def MaximalTorusTransporterDescentStatement : Prop :=
  ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [CharZero F] [IsAlgClosure F K]
    (G : GroupScheme (Spec (CommRingCat.of F))), IsConnectedReductive G →
    ∀ (T S : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G) (j : S.toGrp ⟶ G),
    IsMaximalTorus i → IsMaximalTorus j →
    let b := algebraBaseMap F K
    let Gk := (GroupScheme.baseChange b).obj G
    let Tk := (CommGroupScheme.baseChange b).obj T
    let Sk := (CommGroupScheme.baseChange b).obj S
    let ik := (GroupScheme.baseChange b).map i
    let jk := (GroupScheme.baseChange b).map j
    (∃ (g : rationalPoints Gk) (e : Tk ≅ Sk),
      ik ≫ (Gk.innerIso g).hom = CommGroupScheme.groupHom e.hom ≫ jk) ∧
    ∀ (S' : CommGroupScheme (Spec (CommRingCat.of F))) (j' : S'.toGrp ⟶ G),
      IsMaximalTorus j' →
      ∀ (g h : rationalPoints Gk) (e : Tk ≅ Sk) (e' : Tk ≅ (CommGroupScheme.baseChange b).obj S'),
        ik ≫ (Gk.innerIso g).hom = CommGroupScheme.groupHom e.hom ≫ jk →
        ik ≫ (Gk.innerIso h).hom = CommGroupScheme.groupHom e'.hom ≫
          (GroupScheme.baseChange b).map j' →
        ∀ n : rationalPoints Gk, n ∈ normalizerPoints (T := Tk) ik →
          (∀ σ : K ≃ₐ[F] K, h⁻¹ * rationalConjugate F K G σ h =
            n⁻¹ * (g⁻¹ * rationalConjugate F K G σ g) * rationalConjugate F K G σ n) →
          SubgroupConjugate j j'

end Langlands.GroupScheme
