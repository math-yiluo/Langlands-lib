import Langlands.Stabilization.Local.WeightedPadic.RationalChambers
import Langlands.Stabilization.Local.WeightedPadic.TraceOrbits
import Langlands.Stabilization.Local.WeightedPadic.Descent

/-! # Compatible rational parabolics for the weighted descent formula -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj RealInnerProductSpace

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral GMFamily
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe u v w r

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M N : SourceSpace F}
  {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  {D : Type w} [AddCommGroup D] [Module ℝ D] {Γ : AddSubgroup D}
  {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
  {L : SourceLevi X M} {e : Weighted.HeightImage M.α ≃+ Λ}
  {Q : SourceLevi M N} {d : Weighted.HeightImage N.α ≃+ Γ}
  {P : SourceLevi X N} {R : Finset B} {a b : Submodule ℝ B}

/-- The scheme embedding and the twisted point map agree under composition. -/
def SameComposite (P : SourceLevi X N) (L : SourceLevi X M) (Q : SourceLevi M N) : Prop :=
  P.L.levi ≫ P.L.incl = (Q.L.levi ≫ Q.L.incl) ≫ L.L.levi ≫ L.L.incl ∧
  ∀ n, P.L.chart.j n = L.L.chart.j (Q.L.chart.j n)

/-- The unipotent radical of the composite parabolic. -/
def RadicalProduct (P : SourceLevi X N) (L : SourceLevi X M) (Q : SourceLevi M N) : Prop :=
  ∀ x, x ∈ P.L.chart.U ↔ ∃ u ∈ L.L.chart.U, ∃ v ∈ Q.L.chart.U, x = u * L.L.chart.i v

/-- One face, its intermediate Levi and the chamber system inside that Levi. -/
structure DescentFace (A : RationalChambers P d R a) (Z : ↥(leviSpaces R a)) where
  S : Finset B
  face : S ∈ faces R a
  space : faceSpace R a S = Z.val
  Y : SourceSpace F
  unitary : ∀ g, ‖(Y.D.ω g : ℂ)‖ = 1
  outer : SourceLevi X Y
  inner : SourceLevi Y N
  composite : SameComposite P outer inner
  system : RationalChambers inner d (leviRoots R S) a
  realize : system.realize = A.realize
  compact : outer.L.chart.K = (A.chart A.A.base).L.chart.K
  restrict : ∀ y, y ∈ (system.chart system.A.base).L.chart.K ↔
    outer.L.chart.i y ∈ outer.L.chart.K
  chambers : ∀ T : ↥(parabolics (leviRoots R S) a), ∃ U : ↥(parabolics R a),
    U.val = S ∪ T.val ∧ RadicalProduct (A.chart U) outer (system.chart T)

/-- The smaller Levi is represented in the same Euclidean space, with the
same metric, as the Levi to which one induces. -/
structure DescentGeometry (C : RationalChambers L e R b) (Q : SourceLevi M N)
    (d : Weighted.HeightImage N.α ≃+ Γ) where
  a : Submodule ℝ B
  le : b ≤ a
  P : SourceLevi X N
  composite : SameComposite P L Q
  A : RationalChambers P d R a
  project : ∀ x : Γ, (C.realize (projectLinear Q d e x).val).val =
    (b.orthogonalProjectionOnto (A.realize x.val).val).val
  compact : (A.chart A.A.base).L.chart.K = (C.chart C.A.base).L.chart.K
  base : RadicalProduct (A.chart A.A.base) (C.chart C.A.base) Q
  chambers : ∀ T : ↥(parabolics R b), ∃ U : ↥(parabolics R a),
    T.val ⊆ U.val ∧ RadicalProduct (A.chart U) (C.chart T) Q
  ξ : B
  relative : ξ ∈ a ⊓ bᗮ
  generic : CentreReduction.IsGenericOffset R b (centralSpace R) a ξ
  piece : ∀ Z : ↥(leviSpaces R a), DescentFace A Z
  selected : ∀ Z : ↥(leviSpaces R a), dDescent b (centralSpace R) a Z.val ≠ 0 →
    (piece Z).S = descentSection R b (centralSpace R) ξ Z.val

/-- Existence for prescribed nested Levis, and simultaneous choices for a
Paley–Wiener collection of inducing orbits. -/
def DescentGeometryStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    (L : SourceLevi X M) {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    (e : Weighted.HeightImage M.α ≃+ Λ),
    FullLattice Λ → (∀ g, ‖(X.D.ω g : ℂ)‖ = 1) →
    (∀ {N : SourceSpace F} (Q : SourceLevi M N)
      {D : Type w} [AddCommGroup D] [Module ℝ D] {Γ : AddSubgroup D}
      (d : Weighted.HeightImage N.α ≃+ Γ), FullLattice Γ →
      ∃ (n : ℕ) (R : Finset (EuclideanSpace ℝ (Fin n))) (b : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
        (C : RationalChambers L e R b), Nonempty (DescentGeometry C Q d)) ∧
    (AdmissibleCharacter M →
      ∃ (n : ℕ) (R : Finset (EuclideanSpace ℝ (Fin n))) (b : Submodule ℝ (EuclideanSpace ℝ (Fin n)))
        (C : RationalChambers L e R b) (O : TraceOrbits.{u} e),
        ∀ j, Nonempty (DescentGeometry C (O.source j).Q (O.source j).d))

end Langlands.Stabilization.Local.WeightedPadic
