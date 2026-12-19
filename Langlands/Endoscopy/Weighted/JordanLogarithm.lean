import Langlands.Endoscopy.Weighted.ExponentialNaturality
import Langlands.Endoscopy.Weighted.PrimeToFixed
import Langlands.Endoscopy.TwistedSpaceChart

/-! # The logarithm in the connected twisted centralizer -/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme CharZeroLocalField Langlands.AlgebraicGeometry.PointTopology

universe u v w

/-- Rational points act by conjugation on the dual-number kernel. -/
@[instance_reducible] def rationalAdjointAction {F : Type u} [Field F]
    (D : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom D.X.hom] :
    MulAction (rationalPoints D) (Additive (lieKernel D F)) where
  smul d Y := adjoint D F (AffineWeil.sectionsCoeffEquiv F D d) Y
  one_smul Y := by
    change adjoint D F (AffineWeil.sectionsCoeffEquiv F D 1) Y = Y
    rw [map_one, map_one]
    rfl
  mul_smul d e Y := by
    change adjoint D F (AffineWeil.sectionsCoeffEquiv F D (d * e)) Y = _
    rw [map_mul, map_mul]
    rfl

/-- The logarithm is taken in the subgroup, with the exponential mapped into the
ambient group by the given morphism. -/
def IsSubgroupLog {F : Type u} [Field F] [TopologicalSpace F]
    {G D : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom D.X.hom]
    (k : D ⟶ G) (g : rationalPoints G) (Y : Additive (lieKernel D F)) : Prop :=
  IsTopNilpotent D Y ∧ ∃ d, IsLieExponential D Y d ∧ rationalPoints.map k d = g

/-- The prime-to-p part acts with prime-to-p order on the group scheme. The
unipotent part has a unique logarithm in its connected centralizer. -/
def JordanLogarithmStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G),
    letI : IsAffineHom G.X.hom := hG.isAffineHom
    letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
    WaldspurgerGroupBound F G →
    ∀ {X : Type v} {H : Type w} [Group H] [TopologicalSpace H]
      (B : TwistedSpace (rationalPoints G) X) (i : rationalPoints G →* H) (j : X → H),
      TwistedRealization B i j →
      ∀ (δ ξ : X) (g : rationalPoints G), IsTwistedJordan (residueChar F) B j δ ξ g →
      ∀ α : Aut G, (∀ x, rationalPoints.map α.asIso.hom x = B.ad ξ x) →
        (∀ m : ℕ, j ξ ^ m = 1 → α ^ m = 1) ∧
        (∃ (D : GroupScheme (Spec (CommRingCat.of F))) (k : D ⟶ G), IsConnectedFixed α k) ∧
        ∀ (D : GroupScheme (Spec (CommRingCat.of F))) (k : D ⟶ G), IsConnectedFixed α k →
        IsClosedSubgroup k ∧ ∃ hD : IsConnectedReductive D,
          letI : IsAffineHom D.X.hom := hD.isAffineHom
          letI : IsAffine D.X.left := isAffine_of_isAffineHom D.X.hom
          letI : TopologicalSpace (rationalPoints D) := rationalPointTopology F D.X
          letI := rationalAdjointAction D
          let f := rationalPoints.map k
          IsClosedEmbedding f ∧ WaldspurgerGroupBound F D ∧
          (∀ x, f x ∈ B.centralizer ξ) ∧
          (∃! Y, IsSubgroupLog k g Y) ∧
          ∀ Y, IsSubgroupLog k g Y →
            IsTopNilpotent G (Lie.targetMapLinear k F Y) ∧
            IsLieExponential G (Lie.targetMapLinear k F Y) g ∧
            (∀ x, x ∈ MulAction.stabilizer (rationalPoints D) Y ↔ f x ∈ B.centralizer δ)

end Langlands.Endoscopy.Weighted
