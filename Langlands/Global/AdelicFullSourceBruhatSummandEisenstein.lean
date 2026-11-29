import Langlands.Global.AdelicFullSourceBruhatIntertwiningModel
import Langlands.Global.AdelicIntrinsicRelativeEisensteinSeries
import Langlands.Global.AdelicIntertwiningLeftInvariance

/-! # A full-source Bruhat summand as an Eisenstein series on the outer Levi -/

noncomputable section

open AlgebraicGeometry CategoryTheory Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4000

namespace Langlands.Global.StandardParabolicFamily.StandardBruhatConstantTermData

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {fam : StandardParabolicFamily F G}
  {K : Subgroup (AdelicGroupPoints F G)}

local notation "Idx" => StandardIndex F G fam.i fam.ν
local notation "A" => AdelicGroupPoints F G
local notation "Param[" J "]" => ComplexCharacterParameter F (fam.P J)
local notation "Quot[" J "]" => parabolicQuotientSubgroup F (fam.p J) (fam.iU J) (fam.l J)

attribute [local instance] isClosedImmersion_p closedU

private local instance (Q : Idx) : IsAffineHom (fam.M Q).X.hom :=
  (fam.isCompatible Q).levi.isConnectedReductive.isAffineHom

/-- A Bruhat summand is the relative series of its intertwining value over the target piece. -/
theorem summand_eq_relativeEisensteinSeries {I Q : Idx} (b : fam.StandardBruhatConstantTermData I Q)
    (hKmin : IsIwasawaCompact (fam.p (fam.indexOfSimpleRoots ∅)) K) (w : b.Index) (φ : A → ℂ)
    (lam : Param[I]) :
    b.summand hKmin w φ lam =
      (b.piece w).target.relativeEisensteinSeries (b.intertwiningValue hKmin w φ lam) := rfl

/-- The normalized outer Levi slice of a full-source Bruhat summand is the intrinsic Eisenstein
series of the slice of the normalized intertwined function, at the restricted Weyl transport of
the parameter, times the transported parameter power of the lifted outer split point. -/
def FullSourceBruhatSummandEisensteinStatement {I Q : Idx} (b : fam.StandardBruhatConstantTermData I Q)
    (w : b.FullSourceIndex)
    (hKmin : IsIwasawaCompact (fam.p (fam.indexOfSimpleRoots ∅)) K)
    (hI : IsIwasawaCompact (fam.p I) K)
    (hJ : IsIwasawaCompact (fam.p (b.targetIndex w.val)) K)
    (hL : IsIwasawaCompact ((fam.intrinsicStandardFamily Q).p
        (fam.intrinsicStandardIndex Q (b.targetIndex w.val) (b.targetIndex_le w.val)))
      (K.comap (map F (fam.M Q) G (fam.l Q ≫ fam.p Q)).toMonoidHom)) : Prop :=
  let J := b.targetIndex w.val
  let hJQ := b.targetIndex_le w.val
  let π := b.targetLeviRetraction w.val
  ∃ (c : fam.M J ⟶ fam.M I) (e : Param[I] ≃ₗ[ℂ] Param[J]),
    IsWeylConjugation (fam.p I) (fam.l I) (fam.p J) (fam.l J) (b.lift w.val).val c ∧
    e.toLinearMap = b.transportedParameter w.val ∧
    (∀ mu : RealCharacterParameter F (fam.P I),
      e (imaginaryParameter F (fam.P I) mu) ∈ range (imaginaryParameter F (fam.P J))) ∧
    ∀ φ : A → ℂ, IsLeftInvariantUnder F G Quot[I] φ → ∀ lam : Param[I],
      let T := hI.intertwiningOperator hJ (fam.iU I) (fam.l I) (fam.iU J) c π (b.lift w.val).val φ lam
      IsLeftInvariantUnder F G Quot[J] T ∧
      b.summand hKmin w.val φ lam =
        (b.piece w.val).target.relativeEisensteinSeries (hJ.parameterTwist T (e lam)) ∧
      ∀ (x : fam.relativeSimpleRoots Q → ℝ) (k : K),
        fam.normalizedRelativeLeviSlice x k (b.summand hKmin w.val φ lam) =
          parameterPower F (fam.P J) (e lam) (fam.liftedRelativeSplitPoint hJQ x).val •
            hL.eisensteinSeries (fam.normalizedRelativeLeviSlice x k T)
              (fam.intrinsicNestedParameterEquiv hJQ (e lam))

set_option maxHeartbeats 2000000 in
theorem fullSourceBruhatSummandEisenstein {I Q : Idx} (b : fam.StandardBruhatConstantTermData I Q)
    (w : b.FullSourceIndex)
    (hKmin : IsIwasawaCompact (fam.p (fam.indexOfSimpleRoots ∅)) K)
    (hI : IsIwasawaCompact (fam.p I) K)
    (hJ : IsIwasawaCompact (fam.p (b.targetIndex w.val)) K)
    (hL : IsIwasawaCompact ((fam.intrinsicStandardFamily Q).p
        (fam.intrinsicStandardIndex Q (b.targetIndex w.val) (b.targetIndex_le w.val)))
      (K.comap (map F (fam.M Q) G (fam.l Q ≫ fam.p Q)).toMonoidHom)) :
    b.FullSourceBruhatSummandEisensteinStatement w hKmin hI hJ hL := by
  obtain ⟨c, e, hw, he, him, hval⟩ := b.fullSourceBruhatIntertwiningModel w hKmin hI hJ
  refine ⟨c, e, hw, he, him, fun φ hφ lam => ?_⟩
  intro T
  have hT : IsLeftInvariantUnder F G Quot[b.targetIndex w.val] T :=
    hI.intertwiningOperator_leftInvariant (fam.iU I) (fam.iU (b.targetIndex w.val))
      (b.targetLeviRetraction w.val) hJ (fam.isUnipotentRadical I)
      (fam.isUnipotentRadical (b.targetIndex w.val)) hφ lam hw (fam.isCompatible I).levi
  have hs : b.summand hKmin w.val φ lam =
      (b.piece w.val).target.relativeEisensteinSeries (hJ.parameterTwist T (e lam)) := by
    rw [summand_eq_relativeEisensteinSeries, hval φ hφ lam]
  refine ⟨hT, hs, fun x k => ?_⟩
  rw [hs]
  exact fam.intrinsicRelativeEisensteinSeries (b.targetIndex_le w.val) hJ hL
    (b.piece w.val).target T hT (e lam) x k

end Langlands.Global.StandardParabolicFamily.StandardBruhatConstantTermData
