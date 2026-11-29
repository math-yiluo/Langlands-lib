import Langlands.Global.AdelicConstantTermAutomorphyProof
import Langlands.Global.AdelicIntertwiningLeftInvariance
import Langlands.Global.AdelicEisensteinTwistComparison
import Langlands.Global.AdelicEisensteinWeakBruhatConstantTerm
import Langlands.Global.AdelicParabolicConvolution
import Langlands.Global.AdelicStandardBruhatConstantTerm
import Langlands.Global.CuspidalTestExpansion.FullPiece

/-! # Left invariance of the actual Bruhat cell integral -/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.StandardParabolicFamily.StandardBruhatConstantTermData

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions

variable {F : Type u} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G} {I J : StandardIndex F G fam.i fam.ν}
  (b : fam.StandardBruhatConstantTermData I J)
  {K : Subgroup (AdelicGroupPoints F G)}
  (hKmin : IsIwasawaCompact (fam.p (fam.indexOfSimpleRoots ∅)) K)

local notation "Fun" => AdelicGroupPoints F G → ℂ
local notation "Γ[" L "]" => parabolicQuotientSubgroup F (fam.p L) (fam.iU L) (fam.l L)

/-- The actual intertwining integral of a standard Bruhat cell is invariant under
the adelic radical and rational Levi of its target intersection parabolic. -/
def BruhatCellInvarianceStatement : Prop :=
  ∀ (φ : Fun), Continuous φ → IsLeftInvariantUnder F G Γ[I] φ →
    ∀ (lam : ComplexCharacterParameter F (fam.P I)) (w : b.Index),
      IsLeftInvariantUnder F G Γ[b.targetIndex w] (b.intertwiningValue hKmin w φ lam)

set_option maxHeartbeats 1600000 in
theorem bruhatCellInvariance : b.BruhatCellInvarianceStatement hKmin := by
  intro φ hcont hφ lam w
  let Is := b.sourceIndex w
  let It := b.targetIndex w
  let pc := b.piece w
  let t := b.lift w
  let π := b.targetLeviRetraction w
  let lam' := parameterRestrict pc.source.inclusion lam
  let f := fam.constantTerm Is φ
  let : IsClosedImmersion (fam.p Is).hom.hom.left := fam.isClosedImmersion_p Is
  let : IsClosedImmersion (fam.p It).hom.hom.left := fam.isClosedImmersion_p It
  let : IsClosedImmersion (fam.iU Is ≫ fam.p Is).hom.hom.left := fam.closedU Is
  let : IsClosedImmersion (fam.iU It ≫ fam.p It).hom.hom.left := fam.closedU It
  let hKs : IsIwasawaCompact (fam.p Is) K :=
    (b.sourceIwasawa hKmin w).of_range_eq (by rw [pc.source.inclusion_comp])
  let hKt : IsIwasawaCompact (fam.p It) K :=
    ((pc.iwasawa K hKmin).2).of_range_eq (by rw [pc.target.inclusion_comp])
  have hf : IsLeftInvariantUnder F G Γ[Is] f :=
    (fam.constantTerm_continuous_and_invariant (b.sourceIndex_le w) hcont hφ).2
  have hEs : fam.iU Is ≫ pc.source.inclusion ≫ fam.p I = fam.iU Is ≫ fam.p Is := by
    rw [pc.source.inclusion_comp]
  have hEt : fam.iU It ≫ pc.target.inclusion ≫ fam.p J = fam.iU It ≫ fam.p It := by
    rw [pc.target.inclusion_comp]
  have hIntegral : b.intertwiningValue hKmin w φ lam =
      hKs.intertwiningIntegral (fam.iU Is) (fam.iU It ≫ fam.p It) t.val f lam' := by
    unfold intertwiningValue
    rw [subgroupConstantTerm_congr_hom hEs]
    exact (intertwining_congr_hom pc.source.inclusion_comp hEt
      (b.sourceIwasawa hKmin w) hKs (fam.iU Is) t.val f lam').1
  have hOp := hKs.intertwiningOperator_leftInvariant (fam.iU Is) (fam.iU It) π hKt
    (fam.isUnipotentRadical Is) (fam.isUnipotentRadical It) hf lam' pc.weylLevi
    (fam.isCompatible Is).levi
  have hTwist := hKt.parameterTwist_isLeftInvariantUnder_parabolicQuotient
    (fam.iU It) (fam.l It) (fam.isUnipotentRadical It).1.isUnipotent
    (weylParameter (fam.l Is) pc.conjugation π lam') hOp
  rw [hIntegral]
  intro q hq g
  have heq := hTwist q hq g
  rw [hKs.parameterTwist_intertwiningOperator hKt (fam.iU Is) (fam.l Is) (fam.iU It)
    pc.conjugation π t.val f lam' (q * g),
    hKs.parameterTwist_intertwiningOperator hKt (fam.iU Is) (fam.l Is) (fam.iU It)
      pc.conjugation π t.val f lam' g] at heq
  exact heq

end Langlands.Global.StandardParabolicFamily.StandardBruhatConstantTermData
