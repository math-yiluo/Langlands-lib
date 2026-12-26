import Langlands.GroupScheme.IntegralModel.LocalField
import Langlands.GroupScheme.Torus.HenselianSplitRank
import Langlands.GroupScheme.Rational.SplitRankTransport
import Langlands.GroupScheme.Torus.UnipotentQuotientMaximalSplit
import Langlands.BruhatTits.IntegralModels.DepthZeroInduction

/-! # Split rank of special fibres of smooth models over a nonarchimedean local field -/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.GroupScheme.LocalFieldIntegralModel

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}

/-- The special fibre of a smooth model over the valuation ring of a nonarchimedean local field
has split rank at most the split rank of the generic group: split tori of the special fibre lift
over the Henselian valuation ring. -/
theorem splitRank_specialFibre_le (M : LocalFieldIntegralModel F G) (hM : M.IsSmooth) :
    splitRank M.specialFibre ≤ splitRank G := by
  let : HenselianLocalRing ↥𝒪[F] :=
    Langlands.BruhatTits.IntegralModels.henselianLocalRing_integer
  let : Smooth M.group.X.hom := hM
  have hResidue : splitRank M.specialFibre ≤
      splitRank ((baseChange (Spec.algebraMap ↥𝒪[F] F)).obj M.group) := by
    have h := splitRank_residue_le (K := F)
      (IsLocalRing.residue_surjective (R := ↥𝒪[F])) M.group
    simp only [Spec.algebraMap, IsLocalRing.ResidueField.algebraMap_eq] at h
    exact h
  exact hResidue.trans (splitRank_eq_of_iso M.genericIso).le

/-- A quotient of the special fibre of a smooth model by a smooth connected unipotent closed
subgroup has split rank at most the split rank of the generic group. The residue field is finite,
hence perfect, so the quotient has the split rank of the special fibre. -/
theorem splitRank_quotient_le (M : LocalFieldIntegralModel F G) (hM : M.IsSmooth)
    {N Q : GroupScheme (Spec (CommRingCat.of (IsLocalRing.ResidueField ↥𝒪[F])))}
    [IsAffineHom Q.X.hom] [LocallyOfFiniteType Q.X.hom]
    [Smooth N.X.hom] [ConnectedSpace N.X.left]
    (n : N ⟶ M.specialFibre) (hn : IsClosedSubgroup n) (hN : IsUnipotent N)
    (q : M.specialFibre ⟶ Q) (hq : RelativeRoot.IsFppfQuotient (SubgroupFunctor.range n) q) :
    splitRank Q ≤ splitRank G := by
  let : PerfectField (IsLocalRing.ResidueField ↥𝒪[F]) := PerfectField.ofFinite
  let : LocallyOfFiniteType M.specialFibre.X.hom :=
    inferInstanceAs (LocallyOfFiniteType
      (Limits.pullback.snd M.group.X.hom (IntegralModel.residueBaseMap ↥𝒪[F])))
  exact (splitRank_eq_of_perfect_field_unipotent_quotient n hn hN q hq).symm.le.trans
    (splitRank_specialFibre_le M hM)

end Langlands.GroupScheme.LocalFieldIntegralModel
