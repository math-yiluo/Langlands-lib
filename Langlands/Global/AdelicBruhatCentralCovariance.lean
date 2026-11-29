import Langlands.Global.AdelicTruncationCentralCovariance
import Langlands.Global.AdelicStandardBruhatConstantTerm
import Langlands.Global.AdelicEisensteinUnitaryExponentReduction

/-! # Central covariance of the actual Bruhat summands -/

noncomputable section

open AlgebraicGeometry CategoryTheory TensorProduct MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.StandardParabolicFamily.StandardBruhatConstantTermData

open GroupScheme AdelicGroupPoints Automorphic.GroupSchemeFunctions Langlands.Analysis.Meromorphic
  Langlands.Group.RelativeWeylIndexing

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G} {I J : StandardIndex F G fam.i fam.ν}
  (b : fam.StandardBruhatConstantTermData I J)
  {K : Subgroup (AdelicGroupPoints F G)}
  (hKmin : IsIwasawaCompact (fam.p (fam.indexOfSimpleRoots ∅)) K)

local notation "Param" => ComplexCharacterParameter F (fam.P I)
local notation "Points" => AdelicGroupPoints F G
local notation "Fun" => Points → ℂ
local notation "Z" => fam.positiveSplitComponent fam.top

set_option maxHeartbeats 2800000 in
/-- A standard Bruhat cell has the same scalar on the split centre as the inducing
series. The centre moves through both integrals and the rational coset sum. -/
theorem summand_central_mul (w : b.Index) (φ : Fun)
    (hφ : IsSplitComponentEquivariant (fam.p I) (fam.l I) φ)
    (lam : Param) (z : Z) (g : Points) :
    b.summand hKmin w φ lam (fam.centralPoint z * g) =
      fam.truncationCentralFactor I z lam * b.summand hKmin w φ lam g := by
  let I₁ := b.sourceIndex w
  let p₁ := (b.piece w).source.inclusion
  let haI := fam.le_top I
  let ha₁ := fam.le_top I₁
  let aI := fam.splitLift haI z
  let a₁ := fam.splitLift ha₁ z
  let Zg := fam.centralPoint z
  let v := fam.truncationCentralFactor I z lam
  have hcomm (x : Points) : Zg * x = x * Zg := (fam.centralPoint_commute z x).eq
  have hMapI : map F (fam.P I) G (fam.p I) aI.val = Zg := fam.map_splitLift haI z
  have hMap₁ : map F (fam.P I₁) G (p₁ ≫ fam.p I) a₁.val = Zg := by
    rw [(b.piece w).source.inclusion_comp]
    exact fam.map_splitLift ha₁ z
  have hLift : map F (fam.P I₁) (fam.P I) p₁ a₁.val = aI.val := by
    let : IsClosedImmersion (fam.p I).hom.hom.left := fam.isClosedImmersion_p I
    apply (isClosedEmbedding_map F (fam.P I) G (fam.p I)).injective
    rw [← map_comp_apply_of_hom, hMap₁, hMapI]
  have hHalf : fam.halfModulus I aI.val = 1 := by
    have h := standardNestedHalfModulusCompatibility F G fam I fam.top haI z aI hMapI
    let : IsIso (fam.p fam.top) := fam.isIso_topParabolic
    have hred := fam.connectedReductive.of_iso (asIso (fam.p fam.top))
    have hzero : halfModulusParameter F (fam.P fam.top) = 0 := by
      rw [halfModulusParameter, Lie.connectedReductiveAdjointDeterminant F _ hred, TensorProduct.tmul_zero]
    rw [h, halfModulus, hzero, InducedInnerProductIntegrable.parameterPower_zero]
  have hφz (x : Points) : φ (x * Zg) = φ x := by
    rw [← hcomm x, ← hMapI]
    simpa only [hHalf, one_mul] using fam.splitComponentEquivariant_apply I hφ aI.property x
  let f := subgroupConstantTerm F (fam.iU I₁ ≫ p₁ ≫ fam.p I) φ
  have hf (x : Points) : f (x * Zg) = f x := by
    unfold f subgroupConstantTerm
    simp only [← mul_assoc, hφz]
  let hK₁ := b.sourceIwasawa hKmin w
  let lam₁ := parameterRestrict p₁ lam
  have hH (x : Points) : hK₁.heightPower lam₁ (x * Zg) = v * hK₁.heightPower lam₁ x := by
    rw [← hcomm x, ← hMap₁, hK₁.heightPower_map_mul]
    congr 1
    rw [parameterPower_parameterRestrict, hLift]
    rfl
  have hInt (x : Points) : b.intertwiningValue hKmin w φ lam (x * Zg) =
      v * b.intertwiningValue hKmin w φ lam x := by
    unfold intertwiningValue IsIwasawaCompact.intertwiningIntegral
    rw [← integral_const_mul]
    apply integral_congr_ae
    refine Filter.Eventually.of_forall fun y => ?_
    unfold IsIwasawaCompact.intertwiningIntegrand IsIwasawaCompact.parameterTwist
    change f (_ * (x * Zg)) * hK₁.heightPower lam₁ (_ * (x * Zg)) =
      v * (f (_ * x) * hK₁.heightPower lam₁ (_ * x))
    simp only [← mul_assoc _ x Zg, hf, hH]
    ac_rfl
  rw [(fam.centralPoint_commute z g).eq]
  unfold summand
  rw [← tsum_mul_left]
  refine tsum_congr fun c => ?_
  rw [← mul_assoc, hInt]

variable (r : ParabolicRootPresentation (fam.p I) (fam.l I) (fam.a I))
  [Mono r.data.i.hom.hom.left] [Fintype (relativeWeylGroup r.data.i)]
  [Mono (CommGroupScheme.groupHom r.data.f).hom.hom.left]
  (hA : IsSplitTorus (fam.A I).toGrp) (hT : IsSplitTorus r.data.T.toGrp)

/-- A continuation of a finite sum of standard Bruhat cells has their common central
character on its holomorphy domain. -/
def BruhatSumCentralCovarianceStatement : Prop :=
  ∀ (X : Type) [Fintype X] (cell : X → b.Index) (φ : Fun),
    IsSplitComponentEquivariant (fam.p I) (fam.l I) φ →
    ∀ (S : Param → Fun) (D : Set Param),
      (∀ g, IsMeromorphicInCoordinatesOn (fun lam => S lam g) D) →
      (∃ R, ∀ lam, r.IsRegularParameter hA hT R lam →
        S lam = ∑ x, b.summand hKmin (cell x) φ lam) →
      ∀ lam ∈ D, ∀ (z : Z) (g : Points),
        S lam (fam.centralPoint z * g) = fam.truncationCentralFactor I z lam * S lam g

set_option maxHeartbeats 2200000 in
theorem bruhatSumCentralCovariance : b.BruhatSumCentralCovarianceStatement hKmin r hA hT := by
  intro X _ cell φ hφ S D hS hreg lam hlam z g
  obtain ⟨R, hR⟩ := hreg
  have hright := UnitaryExponent.isMeromorphicInCoordinatesOn_mul_entire
    (c := fam.truncationCentralFactor I z)
    (fun _ chart => fam.differentiable_truncationCentralFactor I z chart) (hS g)
  apply r.eqOn_of_regularParameter hA hT fam.connectedReductive (hS _) hright R _ ⟨hlam, hlam⟩
  intro mu hmu
  rw [hR mu hmu, Finset.sum_apply, Finset.sum_apply, Finset.mul_sum]
  exact Finset.sum_congr rfl fun x _ => b.summand_central_mul hKmin (cell x) φ hφ mu z g

end Langlands.Global.StandardParabolicFamily.StandardBruhatConstantTermData
