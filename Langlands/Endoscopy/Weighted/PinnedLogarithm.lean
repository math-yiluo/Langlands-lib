import Langlands.Endoscopy.Weighted.PinnedDecomposition
import Langlands.Endoscopy.Weighted.TwistedSplitComponent
import Langlands.Endoscopy.Weighted.JordanUnit

/-! # Logarithms and support in the twisted hyperspecial Levi model -/

noncomputable section
open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted
open GroupScheme CharZeroLocalField Langlands.AlgebraicGeometry.PointTopology

universe u v w

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G M : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom]
attribute [local instance] twistedLeviTopology
variable {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B} {m : M ⟶ G}

/-- The exponential coordinate in the ambient Lie algebra and the prime-to-`p`
  coordinate of a twisted point, in the chosen realization. -/
def IsExponentialJordan {H : Type w} [Group H] (B : TwistedSpace (rationalPoints G) X)
    (j : X → H) (δ ξ : X) (Y : Additive (lieKernel G F)) : Prop :=
  IsTopNilpotent G Y ∧ ∃ g, IsLieExponential G Y g ∧ IsTwistedJordan (residueChar F) B j δ ξ g

/-- The support and lattice test for any reductive intersection model. -/
def HasLogarithmSupport (U : TwistedUnit B) (δ : X) (g : rationalPoints G)
    {D : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom D.X.hom]
    (k : D ⟶ G) (Y : Additive (lieKernel D F)) : Prop :=
  letI := rationalAdjointAction D
  let f := rationalPoints.map k
  let S := MulAction.stabilizer (rationalPoints D) Y
  IsClosed (S : Set (rationalPoints D)) ∧ S.map f ≤ B.centralizer δ ∧
  (∀ x, U.test B (B.conj x δ) ≠ 0 → ∃ d, ∃ κ ∈ U.K, x = f d * κ) ∧
  ∀ N : LocalFieldIntegralModel F D, IsReductive N.group → U.K.comap f = N.integralPoints →
    (Y ∈ hyperspecialLattice N ↔ g ∈ U.K) ∧
    ∀ d, U.test B (B.conj (f d) δ) =
      (hyperspecialLattice N).indicator (fun _ => (1 : ℂ)) (d⁻¹ • Y)

/-- Existence and uniqueness of the exponential coordinates, their conjugation
  and Levi restriction, and the connected centralizer form of the unit test. -/
def HasExponentialDecomposition (T : TwistedLeviModel B U m) {H : Type w} [Group H]
    [TopologicalSpace H] (i : rationalPoints G →* H) (j : X → H) : Prop :=
  letI := rationalAdjointAction G
  letI : IsAffineHom M.X.hom := T.isConnectedReductive_levi.isAffineHom
  let R := IsExponentialJordan B j
  let α := chartAutomorphism B U.origin (Aut.of T.δ)
  (∀ δ, IsCompactElement (j δ) → ∃! q : X × Additive (lieKernel G F), R δ q.1 q.2) ∧
  (∀ δ ξ Y, R δ ξ Y → ∀ x, R (B.conj x δ) (B.conj x ξ) (x⁻¹ • Y)) ∧
  (∀ Q : CentralizerPoint T i j, IsConnectedFixed (α Q.point) Q.incl) ∧
  ∀ δ ξ g, IsTwistedJordan (residueChar F) B j δ ξ g →
    ((B.chart U.origin).symm δ ∈ (rationalPoints.map m).range →
      ∃! Z, IsSubgroupLog m g Z ∧ R δ ξ (Lie.targetMapLinear m F Z)) ∧
    (∃ (D : GroupScheme (Spec (CommRingCat.of F))) (k : D ⟶ G), IsConnectedFixed (α ξ) k) ∧
    ∀ (D : GroupScheme (Spec (CommRingCat.of F))) (k : D ⟶ G), IsConnectedFixed (α ξ) k →
      ∃ hD : IsConnectedReductive D,
        letI : IsAffineHom D.X.hom := hD.isAffineHom
        letI := rationalAdjointAction D
        IsClosedEmbedding (rationalPoints.map k) ∧
        (∃! Y, IsSubgroupLog k g Y) ∧
        ∀ Y, IsSubgroupLog k g Y →
          R δ ξ (Lie.targetMapLinear k F Y) ∧
          (Lie.targetMapLinear k F Y ∈ hyperspecialLattice T.ambient ↔ g ∈ U.K) ∧
          (∀ x, x ∈ MulAction.stabilizer (rationalPoints D) Y ↔ rationalPoints.map k x ∈ B.centralizer δ) ∧
          (U.test B ξ ≠ 0 → HasLogarithmSupport U δ g k Y)

/-- Exponential decomposition and the support comparison in every chosen finite chart. -/
def PinnedLogarithmStatement : Prop :=
  ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G M : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {X : Type v} {B : TwistedSpace (rationalPoints G) X} {U : TwistedUnit B} {m : M ⟶ G}
    (T : TwistedLeviModel B U m) (b : ℕ), ChartOrderBound T b → ∀ P : PinnedField T,
      letI := P.topology
      HasExponentialDecomposition T P.incl P.chart

end Langlands.Endoscopy.Weighted
