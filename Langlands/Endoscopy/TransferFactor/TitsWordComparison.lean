import Langlands.Endoscopy.TransferFactor.CanonicalTitsProduct
import Langlands.Endoscopy.TransferFactor.SimpleTitsComparison

/-! # Weyl actions and Galois transport for Tits words -/

noncomputable section

set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.TransferFactor

universe u

private local instance {K : Type u} [Field K] {G : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffineHom G.X.hom] (p : SplitPinning G) : Mono p.inclusion.hom.hom.left :=
  p.isMaximalTorus.2.1.mono

private local instance {F K : Type u} [Field F] [Field K] [Algebra F K]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] :
    IsAffineHom ((GroupScheme.baseChange (algebraBaseMap F K)).obj G).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom (algebraBaseMap F K))
  infer_instance

/-- A canonical section acts by the prescribed Weyl elements. Given the rank-one
comparison, its image contains all Tits products for a rational splitting and
it intertwines the Galois actions. -/
def TitsWordComparisonStatement : Prop :=
  (∀ (K : Type u) [Field K] (G : GroupScheme (Spec (CommRingCat.of K))) [IsAffineHom G.X.hom]
    (p : SplitPinning G) (n : p.rootDatum.weylGroup → normalizerPoints p.inclusion),
    IsCanonicalTitsSection p n → ∀ w, weylAction p.inclusion (n w) = w.val.weightEquiv) ∧
  (SimpleTitsComparisonStatement.{u} →
    ∀ (F K : Type u) [Field F] [Field K] [Algebra F K] [IsSepClosure F K]
      (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffineHom G.X.hom]
      [LocallyOfFiniteType G.X.hom] (d : GaloisPinningData F K G), IsRationalSplitting d →
      ∀ n, IsCanonicalTitsSection d.toSplitPinning n →
      (∀ w t, IsTitsElement d.toSplitPinning w t →
        ∃ v : d.toSplitPinning.rootDatum.weylGroup, t = (n v).val) ∧
      ∀ (σ : K ≃ₐ[F] K) (w : d.toSplitPinning.rootDatum.weylGroup),
        ∃ v : d.toSplitPinning.rootDatum.weylGroup,
          v.val = d.galoisAction σ * w.val * (d.galoisAction σ)⁻¹ ∧
          σ • basePoints F K G (n w).val = basePoints F K G (n v).val)

end Langlands.Endoscopy.TransferFactor
