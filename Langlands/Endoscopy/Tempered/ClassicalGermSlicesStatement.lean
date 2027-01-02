import Langlands.Endoscopy.Tempered.ClassicalCoordinatesStatement
import Langlands.Endoscopy.Tempered.RationalChartStatement
import Langlands.Endoscopy.Tempered.RationalGermSlicesStatement
import Langlands.Endoscopy.Tempered.SplitTraceStatement
import Langlands.Endoscopy.Tempered.EvenTraceStatement

/-! # Trace pairings and character germs on bilinear isometry groups -/

namespace Langlands.Endoscopy.Tempered

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open LieKernel NormedSpace Generic
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
open scoped _root_.Matrix.Norms.Elementwise

universe i v o k

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 4000000
set_option maxRecDepth 10000
set_option synthInstance.maxHeartbeats 120000

/-- A single pair of coordinates works for every nonzero multiple of the
trace form and every rational exponential chart at zero. -/
def ClassicalGermSlices {F Idx : Type} [NontriviallyNormedField F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] [CompleteSpace F] [CharZero F]
    [Fintype Idx] [DecidableEq Idx] (K : Type) [Field K] [Algebra F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} (ρ : MatrixRepresentation G Idx)
    (H : Subgroup (Matrix Idx Idx F)ˣ) (Z : Submodule F (Matrix Idx Idx F))
    [MulAction H Z] (R : Z → Prop) (dim : ℕ) (β₀ : LinearMap.BilinForm F Z) : Prop :=
  ∃ (_ha : IsAffineHom G.X.hom) (_ht : LocallyOfFiniteType G.X.hom),
    ∃ (b : rationalPoints G ≃ₜ* H) (L : Space G ≃L[F] Z),
      (∀ g, (b g).val = ρ.rationalMatrix g) ∧
      (∀ y, (L y).val = ρ.tangentMatrix F y.toMul) ∧
      (∀ g : rationalPoints G, ∀ y, L (g • y) = b g • L y) ∧
      (∃ u : OpenPartialHomeomorph (Space G) (rationalPoints G),
        0 ∈ u.source ∧ u 0 = 1 ∧ (∀ y ∈ u.source, IsLieExponential G y (u y)) ∧
        ConjugacyChart u) ∧
      ∀ c : Fˣ, ∃ B : Pairing G,
        (∀ y z, B.form y z = ((c : F) • β₀) (L y) (L z)) ∧
        ∀ u : OpenPartialHomeomorph (Space G) (rationalPoints G),
          0 ∈ u.source → (∀ y ∈ u.source, IsLieExponential G y (u y)) →
          ∃ e : OpenPartialHomeomorph Z H, (∀ y, b (u y) = e (L y)) ∧
            (∀ y, L y ∈ e.source ↔ y ∈ u.source) ∧
            0 ∈ e.source ∧ e 0 = 1 ∧ (∀ z ∈ e.source, (e z).val.val = exp z.val) ∧
            RationalGermSlices.{i,v,o,k} K b L R dim B ((c : F) • β₀) u e

/-- Realization of the simultaneous germ calculations for the standard
symplectic and odd and even special orthogonal group schemes. -/
def ClassicalGermSlicesStatement : Prop :=
  ∀ {F K : Type} [NontriviallyNormedField F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    [CompleteSpace F] [IsUltrametricDist F] [CharZero F] [Field K] [Algebra F K]
    [IsAlgClosure F K],
    (∀ (a : SplitBC.Family) (n : ℕ),
      letI := SplitBC.adjointAction a n F
      ClassicalGermSlices.{i,v,o,k} K
        (FormIsometry.inclusion (R := CommRingCat.of F) (SplitBC.gram a n F) (a = .oddSO))
        (SplitBC.points a n F) (SplitBC.lieSpace a n F)
        (fun x => ∀ l : ℕ, x.val ^ l = 0 ↔ SplitBC.size a n ≤ l)
        (2*n^2) (SplitBC.lieTrace a n F)) ∧
    ∀ (m : ℕ) (d : Fˣ),
      letI := Generic.evenAdjoint m d
      ClassicalGermSlices.{i,v,o,k} K
        (FormIsometry.inclusion (R := CommRingCat.of F) (EvenOrthogonal.gram m d) True)
        (Generic.evenPoints m d) (EvenOrthogonal.lieSpace m d)
        (fun x => IsNilpotent x.val ∧ x.val ^ (2*m) ≠ 0)
        (2*m*(m+1)) (EvenOrthogonal.lieTrace m d)

end Langlands.Endoscopy.Tempered
