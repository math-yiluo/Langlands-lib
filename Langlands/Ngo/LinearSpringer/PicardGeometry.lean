import Langlands.Ngo.LinearSpringer.BLattice
import Langlands.GroupScheme.Lie.FiniteFreeAlgebraUnitsLie
import Langlands.GroupScheme.Loop.PicardKernel
import Langlands.AlgebraicGeometry.IndSchemeTopology
import Mathlib.FieldTheory.IsAlgClosed.Basic

/-! # Geometric exact sequence and dimension of the linear local Picard group -/

universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.GroupScheme.FiniteFreeAlgebraUnits
open scoped TensorProduct CategoryTheory.MonObj

namespace Langlands.Ngo.LinearSpringer

/-- The local Picard ind-scheme and its affine neutral kernel have dimension
`length (D / B)`. On geometric points the quotient by this kernel is the group
of generic units modulo normalized units, and its fibres are the components. -/
def PicardGeometryStatement : Prop :=
  ∀ {k : Type u} [Field k] [IsAlgClosed k] (P : Polynomial (PowerSeries k)) (hP : P.Monic),
    0 < P.natDegree → (genericPolynomial P).Separable →
    ∀ {n m : ℕ} (b : Module.Basis (Fin n) (CommRingCat.of (PowerSeries k)) (B P))
      (d : Module.Basis (Fin m) (CommRingCat.of (PowerSeries k)) (normalization P)),
      let J := groupScheme b
      let H := groupScheme d
      let F := Loop.grassmannian (k := CommRingCat.of k) J
      let G := Loop.grassmannian (k := CommRingCat.of k) H
      let A := CommAlgCat.of k k
      let C := (E P)ˣ ⧸ normalizationUnits P
      letI : Smooth J.X.hom := smooth b
      letI : Smooth H.X.hom := smooth d
      ∃ (X : IndSchemePresentation (k := CommRingCat.of k) F)
        (Y : IndSchemePresentation (k := CommRingCat.of k) G)
        (L : Loop.PicardLaw (k := CommRingCat.of k) J) (p : F ⟶ G)
        (Q : GroupScheme (Spec (CommRingCat.of k))) (D : Loop.KernelPresentation L p Q),
        X.FiniteType ∧ Y.FiniteType ∧
        Loop.IsLoopMap (FiniteFreeAlgebraUnits.map b d (orderToNormalization P hP)) p ∧
        IsCommMonObj Q.X ∧ IsAffineHom Q.X.hom ∧ LocallyOfFiniteType Q.X.hom ∧
        X.dim = topologicalKrullDim Q.X.left ∧
        topologicalKrullDim Q.X.left = (↑(Module.length (PowerSeries k)
          (normalizationQuotient P hP)) : WithBot ℕ∞) ∧
        Module.length (PowerSeries k) (normalizationQuotient P hP) = (delta P hP : ℕ∞) ∧
        letI := L.group A
        letI : TopologicalSpace (Loop.Grassmannian (k := CommRingCat.of k) J A) := X.geometricTopology
        ∃ (e : LaurentSeries k ⊗[PowerSeries k] B P ≃ₐ[LaurentSeries k] E P)
          (w : Loop.Grassmannian (k := CommRingCat.of k) J A →* C),
          (∀ a, e (1 ⊗ₜ[PowerSeries k] a) = orderMap P a) ∧
          (∀ x : (Loop.loop (k := CommRingCat.of k) J).obj A,
            w (Quotient.mk _ (Loop.ofLoop (k := CommRingCat.of k) J x)) =
              QuotientGroup.mk (Units.map e.toMonoidHom (algebraPointsEquiv b (LaurentSeries k) x))) ∧
          Function.Surjective w ∧ w.ker = (D.incl A).range ∧
          (w.ker : Set (Loop.Grassmannian (k := CommRingCat.of k) J A)) = connectedComponent 1 ∧
          ∀ x y, w x = w y ↔ y ∈ connectedComponent x

end Langlands.Ngo.LinearSpringer
