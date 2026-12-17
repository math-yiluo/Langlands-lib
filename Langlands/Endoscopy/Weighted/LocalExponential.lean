import Langlands.Endoscopy.Weighted.TwistedJordan
import Langlands.GroupScheme.IntegralModel.LieLatticeAdjoint
import Langlands.GroupScheme.IntegralModel.LocalField
import Langlands.GroupScheme.Lie.RepresentationDifferential
import Langlands.GroupScheme.MatrixRepresentationRationalPoints
import Langlands.GroupScheme.Rational.PointTopology
import Langlands.GroupScheme.Reductive.Basic
import Langlands.GroupScheme.Torus.Split
import Langlands.LocalField.ResidueNormalization

/-! # The exponential on the topologically nilpotent cone over a local field -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme CharZeroLocalField Langlands.AlgebraicGeometry.PointTopology

universe u

section Bound

variable (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- The exponential bound for absolute rank `r` and dimension `d`. The two inequalities
express the maximum without having to choose a maximizer of the totient constraint. -/
def WaldspurgerBound (r d : ℕ) : Prop :=
  ∃ e : ℕ, 0 < e ∧ FML.ord F (residueChar F : F) = ((e : ℤ) : WithTop ℤ) ∧
    d * e + 1 < residueChar F ∧
    ∀ m : ℕ, 0 < m → m.totient ≤ r → m * e + 1 < residueChar F

/-- Test the rank condition on all geometric split subtori, including the trivial one.
For smooth groups the dimension is that of the tangent space at one. -/
def WaldspurgerGroupBound (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] : Prop :=
  ∀ (I : Type u) [Finite I]
    (i : splitTorus (Spec (CommRingCat.of (AlgebraicClosure F))) I ⟶
      (GroupScheme.baseChange (toAlgebraicClosure F)).obj G),
    IsClosedSubgroup i → WaldspurgerBound F (Nat.card I) (Module.finrank F (Additive (lieKernel G F)))

end Bound

section Graph

variable {F : Type u} [Field F] [TopologicalSpace F]
  (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]

/-- Every algebraic representation carries `X` to a topologically nilpotent matrix. -/
def IsTopNilpotent (X : Additive (lieKernel G F)) : Prop :=
  ∀ (n : ℕ) (ρ : MatrixRepresentation G (Fin n)),
    Tendsto (fun m : ℕ => (ρ.kernelDifferential F X) ^ m) atTop (𝓝 0)

/-- In every algebraic representation the exponential series converges to the
matrix of the given rational point. -/
def IsLieExponential (X : Additive (lieKernel G F)) (g : rationalPoints G) : Prop :=
  ∀ (n : ℕ) (ρ : MatrixRepresentation G (Fin n)),
    HasSum (fun m : ℕ => (m.factorial : F)⁻¹ • (ρ.kernelDifferential F X) ^ m)
      (ρ.rationalMatrix g : Matrix (Fin n) (Fin n) F)

end Graph

/-- The exponential on the whole topologically nilpotent set is a bijection to the
whole topologically unipotent set. Both directions use the matrix series graph. -/
def LocalExponentialStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G),
    letI : IsAffineHom G.X.hom := hG.isAffineHom
    letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
    WaldspurgerGroupBound F G →
      (∀ X, IsTopNilpotent G X →
        (∃! g, IsLieExponential G X g) ∧
        ∀ g, IsLieExponential G X g → IsTopUnipotent (residueChar F) g) ∧
      (∀ g : rationalPoints G, IsTopUnipotent (residueChar F) g →
        ∃! X, IsTopNilpotent G X ∧ IsLieExponential G X g)

end Langlands.Endoscopy.Weighted
