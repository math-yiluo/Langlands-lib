import Langlands.Ngo.Local.AffineSpringer
import Langlands.AlgebraicGeometry.IndSchemePresentation.Dimension

/-! # Dimension of the complement of the regular Springer locus -/

universe u
open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.GroupScheme.Loop

namespace Langlands.Ngo.Local

/-- Dimension measured by monic integral affine families disjoint from
an open subfunctor. Nonzero coefficient rings exclude the empty scheme. -/
noncomputable def complementDimension {K : Type u} [Field K]
    {U F : CommAlgCat.{u} K ⥤ Type (u+1)} (i : U ⟶ F) : WithBot ℕ∞ :=
  ⨆ (A : CommAlgCat.{u} K) (_ : IsDomain A) (x : F.obj A)
    (_ : IndSchemePresentation.IsMonicFamily (k := CommRingCat.of K) (F := F) x)
    (_ : ∀ (B : CommAlgCat.{u} K) [Nontrivial B] (f : A ⟶ B), F.map f x ∉ Set.range (i.app B)),
    ringKrullDim A

/-- Ngô, Proposition 3.7.1, on a split geometric disc. -/
def NonregularDimensionDropStatement : Prop :=
  ∀ {k K : Type u} [Field k] [Finite k] [Field K] [Algebra k K]
    [Algebra.IsAlgebraic k K] [IsAlgClosed K]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (p : SplitPinning G), GoodCharacteristic k p.base →
    ∀ b : SchemeAction G (Lie.vectorScheme G), Lie.RepresentsAdjoint G b →
    ∀ χ : Lie.vectorScheme G ⟶ toralBase k p.rootDatum, IsCharacteristicMap p χ →
    ∀ ε : toralBase k p.rootDatum ⟶ Lie.vectorScheme G, IsKostantSection p χ ε →
    ∀ a : DiscParameter K p, GenericRegular p a →
    ∀ M : IndSchemePresentation (affineSpringer p b ε a).toFunctor,
      complementDimension (K := K) (springerDatum p b ε a).regularInclusion < M.dim

end Langlands.Ngo.Local
