import Langlands.GroupScheme.Loop.Springer
import Langlands.Ngo.Grassmannian.ReductiveIndProjective
import Langlands.AlgebraicGeometry.IndSchemePresentation.AffineImmersion

/-! # The affine Springer fibre as a closed subfunctor -/

universe u
open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme.Loop

/-- The closed immersion and strict ind-representability in Ngô,
Proposition 3.2.1, for a section into an affine scheme with action. -/
def SpringerClosedStatement : Prop :=
  (∀ {k : CommRingCat.{u}} {G : GroupScheme (Spec (CommRingCat.of (PowerSeries k)))}
    [IsAffineHom G.X.hom] (D : SpringerDatum G) [IsAffineHom D.V.hom],
      IsClosedImmersionOnAffines D.fibre.ι) ∧
  ∀ (k K : Type u) [Field k] [Finite k] [Field K] [Algebra k K] [Module.Finite k K]
    (G : GroupScheme (Spec (CommRingCat.of (PowerSeries K)))) (_ : IsReductive G)
    (D : SpringerDatum (k := CommRingCat.of K) G) [IsAffineHom D.V.hom],
      let E := Langlands.CommAlgCat.extendScalars (CommRingCat.of k) K
      let α := Functor.whiskerLeft E D.fibre.ι
      IsClosedImmersionOnAffines α ∧
      ∃ (P : IndSchemePresentation (E ⋙ grassmannian (k := CommRingCat.of K) G))
        (Q : IndSchemePresentation (E ⋙ D.fibre.toFunctor)) (i : ∀ n, Q.X n ⟶ P.X n),
        P.Projective ∧ Q.Projective ∧ (∀ n, IsClosedImmersion (i n).left) ∧
          ∀ n (A : CommAlgCat.{u} (CommRingCat.of k))
            (y : (algSpec _).obj (Opposite.op A) ⟶ Q.X n),
            α.app A (Q.points n A y) = P.points n A (y ≫ i n)

end Langlands.GroupScheme.Loop
