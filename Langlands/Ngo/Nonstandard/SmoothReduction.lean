import Langlands.Ngo.Nonstandard.ProPPowerProof
import Langlands.Ngo.Nonstandard.TorusHaar
import Langlands.Ngo.Nonstandard.HaarTransportProof
import Langlands.GroupScheme.IntegralModel.CongruenceIndex
import Langlands.AlgebraicGeometry.PointTopology.RationalPointHaarProof
import Langlands.Analysis.Local.CompactOpenIndexHaarProof
import Langlands.Ngo.Counting.PicardPoints
import Langlands.AlgebraicGeometry.PointTopology.RepresentedSubgroup
import Langlands.BruhatTits.IntegralModels.DepthZeroInduction

/-! # Matched volumes and special fibre orders for smooth integral models -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
open CategoryTheory AlgebraicGeometry MeasureTheory
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open scoped CategoryTheory.MonObj ValuativeRel ENNReal

namespace Langlands.Ngo.Nonstandard
open Counting

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {J K : CommGroupScheme (Spec (CommRingCat.of F))}
  (M : IntegralModel ↥𝒪[F] F J.toGrp) (N : IntegralModel ↥𝒪[F] F K.toGrp)

local notation "R" => rationalPoints J.toGrp
local notation "S" => rationalPoints K.toGrp

/-- A morphism with an inverse up to a prime-to-residue-characteristic power
on first congruence subgroups, preserving those subgroups in both directions. -/
structure CongruenceComparison (p : J ⟶ K) where
  g : S →* R
  n : ℕ
  coprime : (ringChar 𝓀[F]).Coprime n
  forwards : ∀ x ∈ M.congruenceSubgroupAt 1,
    rationalPoints.map (CommGroupScheme.groupHom p) x ∈ N.congruenceSubgroupAt 1
  backwards : ∀ y ∈ N.congruenceSubgroupAt 1, g y ∈ M.congruenceSubgroupAt 1
  gf : ∀ x ∈ M.congruenceSubgroupAt 1,
    g (rationalPoints.map (CommGroupScheme.groupHom p) x) = x ^ n
  fg : ∀ y ∈ N.congruenceSubgroupAt 1,
    rationalPoints.map (CommGroupScheme.groupHom p) (g y) = y ^ n

variable [IsAffine J.X.left] [LocallyOfFiniteType J.X.hom]
  [IsAffine K.X.left] [LocallyOfFiniteType K.X.hom]

local instance smoothReductionTopologicalSpaceR : TopologicalSpace R := rationalPointTopology F J.X
local instance smoothReductionIsTopologicalGroupR : IsTopologicalGroup R := rationalPoint_isTopologicalGroup F J.toGrp
local instance smoothReductionT2SpaceR : T2Space R := rationalPoint_t2Space F J.toGrp
local instance smoothReductionMeasurableSpaceR : MeasurableSpace R := borel _
local instance smoothReductionBorelSpaceR : BorelSpace R := ⟨rfl⟩
local instance smoothReductionTopologicalSpaceS : TopologicalSpace S := rationalPointTopology F K.X
local instance smoothReductionIsTopologicalGroupS : IsTopologicalGroup S := rationalPoint_isTopologicalGroup F K.toGrp
local instance smoothReductionT2SpaceS : T2Space S := rationalPoint_t2Space F K.toGrp
local instance smoothReductionMeasurableSpaceS : MeasurableSpace S := borel _
local instance smoothReductionBorelSpaceS : BorelSpace S := ⟨rfl⟩

/-- The full integral volume is the special fibre order times the first
congruence volume. -/
theorem volume_smooth_integralPoints (hM : M.IsSmooth) (dt : pointMeasure J)
    [dt.IsHaarMeasure] :
    dt (M.integralPoints : Set R) = (Nat.card (rationalPoints M.specialFibre) : ℝ≥0∞) *
      dt (M.congruenceSubgroupAt 1 : Set R) := by
  let : HenselianLocalRing ↥𝒪[F] := Langlands.BruhatTits.IntegralModels.henselianLocalRing_integer
  rw [← M.relIndex_congruenceSubgroupAt_one hM]
  exact (Haar.relIndex_mul_measure dt M.integralPoints (M.congruenceSubgroupAt 1)
    (integralOpen_compact M) (integralOpen M).isOpen (M.localFieldCongruenceOpenSubgroup 1).isOpen
    (M.congruenceSubgroupAt_le_integralPoints 1)).symm

namespace CongruenceComparison

variable {M N} {p : J ⟶ K} (C : CongruenceComparison M N p)
local notation "f" => rationalPoints.map (CommGroupScheme.groupHom p)

include C in
/-- Pro-p bijectivity of the powers gives a bijection on the specified subgroups. -/
theorem bijOn : Set.BijOn (f) (M.congruenceSubgroupAt 1 : Set R)
    (N.congruenceSubgroupAt 1 : Set S) := by
  have hM := proPPower _ _ _ (M.localField_isProP_congruenceSubgroupAt 1) C.coprime
  have hN := proPPower _ _ _ (N.localField_isProP_congruenceSubgroupAt 1) C.coprime
  refine ⟨fun _ hx => C.forwards _ hx, ?_, ?_⟩
  · intro x hx y hy hxy
    apply hM.injOn hx hy
    exact (C.gf x hx).symm.trans ((congrArg C.g hxy).trans (C.gf y hy))
  · intro y hy
    obtain ⟨z, hz, hzy⟩ := hN.surjOn hy
    exact ⟨C.g z, C.backwards z hz, (C.fg z hz).trans hzy⟩

include C in
theorem congruence_volume (dt : pointMeasure J) (du : pointMeasure K)
    (hm : MatchesHaar (f) dt du) :
    dt (M.congruenceSubgroupAt 1 : Set R) = du (N.congruenceSubgroupAt 1 : Set S) := by
  let := rationalPoint_secondCountableTopology F J.toGrp
  have he := C.bijOn.image_eq
  have ho : IsCompactOpenIso (f) (M.localFieldCongruenceOpenSubgroup 1) := by
    refine ⟨continuous_rationalPointMap F (CommGroupScheme.groupHom p).hom.hom,
      isCompact_iff_compactSpace.mpr (M.localField_isProP_congruenceSubgroupAt 1).compactSpace,
      C.bijOn.injOn, ?_⟩
    exact he.symm ▸ (N.localFieldCongruenceOpenSubgroup 1).isOpen
  rw [← he]
  exact hm.image_eq ho Set.Subset.rfl

include C in
/-- Under matched measures, equality of integral volumes is equivalent to
equality of the two special fibre orders. -/
theorem volume_eq_iff (hM : M.IsSmooth) (hN : N.IsSmooth) (dt : pointMeasure J)
    (du : pointMeasure K) (hm : MatchesHaar (f) dt du) :
    dt (M.integralPoints : Set R) = du (N.integralPoints : Set S) ↔
      Nat.card (rationalPoints M.specialFibre) = Nat.card (rationalPoints N.specialFibre) := by
  have := hm.1
  have := hm.2.1
  have hpos : 0 < dt (M.congruenceSubgroupAt 1 : Set R) :=
    (M.localFieldCongruenceOpenSubgroup 1).isOpen.measure_pos dt ⟨1, (M.congruenceSubgroupAt 1).one_mem⟩
  have hc : IsCompact (M.congruenceSubgroupAt 1 : Set R) :=
    isCompact_iff_compactSpace.mpr (M.localField_isProP_congruenceSubgroupAt 1).compactSpace
  have ht : dt (M.congruenceSubgroupAt 1 : Set R) < ⊤ := hc.measure_lt_top
  rw [volume_smooth_integralPoints M hM dt, volume_smooth_integralPoints N hN du,
    ← C.congruence_volume dt du hm, ENNReal.mul_left_inj hpos.ne' ht.ne, Nat.cast_inj]

end CongruenceComparison
end Langlands.Ngo.Nonstandard
