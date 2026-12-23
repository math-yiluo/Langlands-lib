import Langlands.Stabilization.Geometric.GeometricLeviExpansion
import Langlands.Stabilization.Geometric.SL2IdentityOrbit

/-! # The diagonal Levi in the geometric expansions of split SL₂ -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.Global Langlands.GroupScheme
open SpecialLinear.BinaryUpper
open scoped CategoryTheory.MonObj Classical

universe u v w r

namespace Langlands.Stabilization.Geometric

variable {F : Type u} [Field F] [NumberField F] {A : CoefficientCase.{u,v,w,r} F}
    {L : OrbitalLevis A}

/-- Identification of the ordinary single-component data with split `SL₂`,
the diagonal inclusion and trivial central data. The proper Levi list has
one member and the torus has no proper elliptic data. -/
structure SL2LeviData (X : GeometricLeviExpansion.{u,v,w,r,u} L) where
  j : L.Index
  unique : ∀ i, i = j
  component : (L.levi j).M.G.Index
  singleG : Subsingleton A.G.Index
  singleM : Subsingleton (L.levi j).M.G.Index
  ambient : (A.G.component ((L.levi j).embedding.index component)).G ≅
    SpecialLinear.groupScheme (Fin 2) (CommRingCat.of F)
  torus : ((L.levi j).M.G.component component).G ≅
    (Diagonalizable.groupScheme (CommRingCat.of F) DiagonalLattice).toGrp
  diagonal : (L.levi j).embedding.map component ≫ ambient.hom =
    torus.hom ≫ diagonalInclusion (CommRingCat.of F)
  trivialCenter : ∀ U : Over (Spec (CommRingCat.of F)), Subsingleton (U ⟶ A.Z.Z.toGrp.X)
  trivialCharacter : ∀ z, A.ζ.character z = 1
  quasiSplit : A.G.toMultipleGroup.IsQuasiSplit
  noProper : IsEmpty (L.levi j).M.C.proper.reps.Index
  action : ∀ [_inst : Finite (sl2DiagonalWeyl F)],
    X.weyl j = SplitIdentity.weyl (sl2DiagonalWeyl F)

namespace SL2LeviData

variable {X : GeometricLeviExpansion.{u,v,w,r,u} L} (D : SL2LeviData X)

/-- The ordinary-index expression on the torus before the ambient Weyl factor. -/
def orbital (f : A.T.space) : ℂ :=
  (X.inner D.j).endoscopicWeighted (fun x => X.I D.j x f)

/-- The identity contribution of (10.9) on the diagonal torus. -/
def transferred (f : A.T.space) : ℂ :=
  (X.inner D.j).identityWeighted (fun x => X.I D.j x f) (X.quasiSplit D.quasiSplit D.j)

/-- The stable weighted expression at the identity torus datum. -/
def stable (f : A.T.space) : ℂ :=
  ∑ᶠ δ : ↥(X.inner D.j).Δ,
    (L.levi D.j).M.C.b (X.quasiSplit D.quasiSplit D.j) δ.val *
      X.S D.j (.inr ⟨X.quasiSplit D.quasiSplit D.j⟩) δ f

end SL2LeviData

/-- Apply Theorem 10.1 and the identity orbit count to the diagonal torus.
The last implication uses the smaller trace expansions with empty proper
Levi sums. -/
def SL2LeviExpansionStatement : Prop :=
  ∀ {F : Type u} [Field F] [NumberField F] {A : CoefficientCase.{u,v,w,r} F}
    {L : OrbitalLevis A} {X : GeometricLeviExpansion.{u,v,w,r,u} L}
    (D : SL2LeviData X) (T : GeometricTrace A) (f : A.T.space), X.Inputs T f →
    Nat.card (sl2DiagonalWeyl F) = 2 ∧ X.ratio D.j = 1 / 2 ∧
    D.orbital f = D.transferred f ∧
    T.endoscopicDifference f = (1 / 2) * D.orbital f ∧
    T.residualDifference D.quasiSplit f = (1 / 2) * D.stable f ∧
    (∃ _inst : Finite (sl2DiagonalWeyl F),
      let P := SplitIdentity.pair (sl2DiagonalWeyl F)
      Nat.card P.Left = 1 ∧ Nat.card P.Right = 1 ∧
      P.groupCoefficient = 1 ∧ P.leviCoefficient = 1 ∧ P.extensionCoefficient = 1 ∧
      (∑ᶠ _ : P.Left, P.leftWeight * D.stable f) = T.residualDifference D.quasiSplit f ∧
      (∑ᶠ _ : P.Right, P.rightWeight * D.stable f) - T.residualDifference D.quasiSplit f = 0) ∧
    ((∀ e g, (A.C.proper.aux e).Match f g → T.lowerValue e g = A.C.lowerForm .orbital e g) →
      D.transferred f = D.stable f)

end Langlands.Stabilization.Geometric
