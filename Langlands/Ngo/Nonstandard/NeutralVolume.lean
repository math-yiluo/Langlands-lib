import Langlands.Ngo.Nonstandard.SmoothReduction
import Langlands.GroupScheme.IntegralModel.PowerComparison
import Langlands.Ngo.Counting.IsogenyCount
import Langlands.GroupScheme.IntegralModel.UnramifiedSmoothHomExtensionProof

/-! # Matched Haar measures and smooth models with connected special fibres -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MeasureTheory
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.LocalGalois.Separable Langlands.GroupScheme.GaloisPointComparison
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Ngo.Nonstandard
open Counting IntegralModel

universe u

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {J K : CommGroupScheme (Spec (CommRingCat.of F))}
  {M : IntegralModel ↥𝒪[F] F J.toGrp} {N : IntegralModel ↥𝒪[F] F K.toGrp}
  {p : J ⟶ K}

/-- The two model homomorphisms restrict to the first congruence subgroups. -/
def congruenceOfPowerComparison (c : PowerComparison M N p) : CongruenceComparison M N p where
  g := rationalPoints.map (CommGroupScheme.groupHom c.q)
  n := c.n
  coprime := (CharP.prime_ringChar 𝓀[F]).coprime_iff_not_dvd.mpr
    (mt (ringChar.spec 𝓀[F] c.n).mpr c.unit)
  forwards _ hx := c.forward.map_mem_congruenceSubgroupAt 1 hx
  backwards _ hy := c.backward.map_mem_congruenceSubgroupAt 1 hy
  gf x _ := PowerComparison.comp_pow c.pq x
  fg y _ := PowerComparison.comp_pow c.qp y

/-- Connected special fibres of the two smooth models have equal orders. -/
theorem special_card_of_powerComparison (c : PowerComparison M N p)
    (hM : M.IsSmooth) (hN : N.IsSmooth) [ConnectedSpace M.specialFibre.X.left]
    [ConnectedSpace N.specialFibre.X.left] :
    Nat.card (rationalPoints M.specialFibre) = Nat.card (rationalPoints N.specialFibre) := by
  have : Smooth M.group.X.hom := hM
  have : Smooth M.specialFibre.X.hom :=
    inferInstanceAs (Smooth (pullback.snd M.group.X.hom (residueBaseMap ↥𝒪[F])))
  have hi := c.special_isIsogeny hM hN
  have : IsFinite c.forward.specialFibreMap.hom.hom.left := hi.1
  have : Surjective c.forward.specialFibreMap.hom.hom.left := hi.2.2
  exact card_rationalPoints_of_smooth 𝓀[F] c.forward.specialFibreMap

/-- Test a generic homomorphism on integral points over the maximal unramified extension. -/
def PreservesUnramifiedPoints (M : IntegralModel ↥𝒪[F] F J.toGrp)
    (N : IntegralModel ↥𝒪[F] F K.toGrp) (p : J ⟶ K) : Prop :=
  ∀ g ∈ M.baseChangeUnramified.integralPoints,
    rationalPoints.map ((GroupScheme.baseChange (baseMap F (inertiaFixedField F))).map
      (CommGroupScheme.groupHom p)) g ∈ N.baseChangeUnramified.integralPoints

/-- For smooth models, testing both directions on unramified points suffices. -/
theorem powerComparison_iff (hM : M.IsSmooth) (hN : N.IsSmooth) :
    Nonempty (PowerComparison M N p) ↔ PreservesUnramifiedPoints M N p ∧
      ∃ (q : K ⟶ J) (n : ℕ), (ringChar 𝓀[F]).Coprime n ∧ p ≫ q = n • 𝟙 J ∧
        q ≫ p = n • 𝟙 K ∧ PreservesUnramifiedPoints N M q := by
  constructor
  · rintro ⟨c⟩
    exact ⟨c.forward.unramifiedIntegralPoints_map_le, c.q, c.n,
      (congruenceOfPowerComparison c).coprime, c.pq, c.qp, c.backward.unramifiedIntegralPoints_map_le⟩
  · rintro ⟨hp, q, n, hn, hpq, hqp, hq⟩
    obtain ⟨a⟩ := unramifiedSmoothHomExtension F _ _ (CommGroupScheme.groupHom p) M N hM hp
    obtain ⟨b⟩ := unramifiedSmoothHomExtension F _ _ (CommGroupScheme.groupHom q) N M hN hq
    exact ⟨⟨q, n, mt (ringChar.spec 𝓀[F] n).mp
      ((CharP.prime_ringChar 𝓀[F]).coprime_iff_not_dvd.mp hn), hpq, hqp, a, b⟩⟩

variable [IsAffine J.X.left] [LocallyOfFiniteType J.X.hom]
  [IsAffine K.X.left] [LocallyOfFiniteType K.X.hom]

local notation "R" => rationalPoints J.toGrp
local notation "S" => rationalPoints K.toGrp
local instance neutralVolumeTopologicalSpaceR : TopologicalSpace R := rationalPointTopology F J.X
local instance neutralVolumeMeasurableSpaceR : MeasurableSpace R := borel _
local instance neutralVolumeTopologicalSpaceS : TopologicalSpace S := rationalPointTopology F K.X
local instance neutralVolumeMeasurableSpaceS : MeasurableSpace S := borel _

/-- Matched measures give equal integral volumes on smooth models with
connected special fibres when the prime-to-characteristic comparison extends. -/
theorem volume_eq_of_powerComparison (c : PowerComparison M N p)
    (hM : M.IsSmooth) (hN : N.IsSmooth) [ConnectedSpace M.specialFibre.X.left]
    [ConnectedSpace N.specialFibre.X.left] (dt : pointMeasure J) (du : pointMeasure K)
    (hm : MatchesHaar (rationalPoints.map (CommGroupScheme.groupHom p)) dt du) :
    dt (M.integralPoints : Set R) = du (N.integralPoints : Set S) :=
  ((congruenceOfPowerComparison c).volume_eq_iff hM hN dt du hm).mpr
    (special_card_of_powerComparison c hM hN)

end Langlands.Ngo.Nonstandard
