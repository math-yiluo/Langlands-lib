import Langlands.Endoscopy.TwistedTransferFactor.FixedCocycle
import Langlands.Endoscopy.TransferFactor.SplittingPoints
import Langlands.GroupScheme.Torus.WeilRestrictionNormOneCharacters

/-! # The action of the twist on the torus product of the splitting cocycle -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TwistedTransferFactor

open Langlands.GroupScheme TransferFactor FixedTorus

universe u

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  {T : CommGroupScheme (Spec (CommRingCat.of F))}

local notation "BC" => CommGroupScheme.baseChange (algebraBaseMap F K)

/-- The transported positive roots are stable under the twist. The permutation acts
on roots by inverse pullback and on coroots by pushforward. -/
structure SplittingAction (d : GaloisPinningData F K G) (θ : T ≅ T)
    (e : d.toSplitPinning.torus ≅ (BC).obj T) where
  perm : d.rootIndex ≃ d.rootIndex
  positive : ∀ j, d.toSplitPinning.base.IsPos j ↔ d.toSplitPinning.base.IsPos (perm j)
  root : ∀ j, transportedRoot d e (perm j) = (BC).map θ.inv ≫ transportedRoot d e j
  coroot : ∀ j, d.toSplitPinning.rootDatum.coroot (perm j) ≫ e.hom =
    (d.toSplitPinning.rootDatum.coroot j ≫ e.hom) ≫ (BC).map θ.hom

namespace SplittingAction

/-- Equation (2.2.2) on all the transported roots. -/
def Invariant {d : GaloisPinningData F K G} {θ : T ≅ T}
    {e : d.toSplitPinning.torus ≅ (BC).obj T} (b : SplittingAction d θ e)
    (a : splitCharacters F K T → Kˣ) : Prop :=
  ∀ j, a (transportedRoot d e (b.perm j)) = a (transportedRoot d e j)

/-- Product of the transported coroots over an arbitrary set of indices. -/
def product (d : GaloisPinningData F K G) (e : d.toSplitPinning.torus ≅ (BC).obj T)
    (a : splitCharacters F K T → Kˣ) (P : d.rootIndex → Prop) : Points K T :=
  ∏ᶠ (j : d.rootIndex) (_ : P j), Splitting.eval T (d.toSplitPinning.rootDatum.coroot j ≫ e.hom)
    (a (transportedRoot d e j))

end SplittingAction

/-- The product over a stable set is fixed. This applies to commuting permutations
and to the inversion set used by the ordinary splitting cocycle. -/
def SplittingActionStatement : Prop :=
  ∀ {F K : Type u} [Field F] [Field K] [Algebra F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
    {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {d : GaloisPinningData F K G} {θ : T ≅ T}
    {e : d.toSplitPinning.torus ≅ (CommGroupScheme.baseChange (algebraBaseMap F K)).obj T}
    (b : SplittingAction d θ e) (a : splitCharacters F K T → Kˣ), b.Invariant a →
    (∀ P : d.rootIndex → Prop, (∀ j, P j ↔ P (b.perm j)) →
      onPoints K θ.hom (SplittingAction.product d e a P) = SplittingAction.product d e a P) ∧
    (∀ ζ : d.rootIndex ≃ d.rootIndex, Function.Commute ζ b.perm →
      let x := SplittingAction.product d e a (fun j => d.toSplitPinning.base.IsPos j ∧
        ¬ d.toSplitPinning.base.IsPos (ζ.symm j))
      onPoints K θ.hom x = x) ∧
    ∀ σ : K ≃ₐ[F] K, onPoints K θ.hom (splittingTorusPart d a e σ) = splittingTorusPart d a e σ

end Langlands.Endoscopy.TwistedTransferFactor
