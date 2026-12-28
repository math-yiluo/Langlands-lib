import Langlands.Ngo.Hitchin.BoundaryDisc

/-! # An integral branch of a finite flat cover over a coordinate disc -/

noncomputable section
universe u
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry

namespace Langlands.Ngo.Hitchin

set_option autoImplicit false

/-- The component through a specified closed point is the spectrum of the local
    integral closure of the disc ring in a finite extension of its fraction field. -/
def DiscBranchStatement : Prop :=
  ∀ {k : Type u} [Field k] {X Z : Over (Spec (.of k))}
    {H : CommGroupScheme X.left} {D : NeutralKernel.Support (X := X) H} {v : D.bad}
    (d : D.Disc v) [SmoothOfRelativeDimension 1 X.hom] [IsProper X.hom]
    [SmoothOfRelativeDimension 1 Z.hom] (p : Z ⟶ X) [IsFinite p.left] [Flat p.left]
    (y : Z.left), IsClosed ({y} : Set Z.left) → p.left y = v.val →
    ∃ (F : Type u) (_ : Field F) (_ : Algebra (LaurentSeries k) F)
      (_ : Algebra (PowerSeries k) F) (_ : IsScalarTower (PowerSeries k) (LaurentSeries k) F)
      (_ : FiniteDimensional (LaurentSeries k) F),
      let A := integralClosure (PowerSeries k) F
      ∃ (_ : IsLocalRing A) (m : Spec (.of A) ⟶ Z.left)
        (hm : m ≫ p.left = Spec.algebraMap (PowerSeries k) A ≫ d.p),
        IsOpenImmersion (pullback.lift (Spec.algebraMap (PowerSeries k) A) m hm.symm) ∧
        IsClosedImmersion (pullback.lift (Spec.algebraMap (PowerSeries k) A) m hm.symm) ∧
        m (IsLocalRing.closedPoint A) = y

end Langlands.Ngo.Hitchin
