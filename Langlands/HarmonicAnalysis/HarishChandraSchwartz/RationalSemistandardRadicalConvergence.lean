import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSemistandardConstantTermEstimate
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalConstantTermEstimateProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalConstantTermConvergenceReduction
import Langlands.BruhatTits.SpecialCompact.JointBasisProof

/-! # Radical convergence at every semistandard parabolic -/

noncomputable section

set_option maxRecDepth 4096
set_option maxHeartbeats 1000000

universe u

open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Aubert.General Langlands.GroupScheme

namespace Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing


attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {i : S.toGrp ⟶ G}

open Langlands.BruhatTits.SpecialCompact Langlands.Haar

variable (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i)
  {ν : cocharacterLattice S} (hν : IsGenericCocharacter i ν)
  {K : OpenSubgroup (rationalPoints G)} (hK : IsCompact (K : Set (rationalPoints G)))
  (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) K.toSubgroup)
  {N : ℕ} [Nonempty (Fin N)] {ρ : MatrixRepresentation G (Fin N)}
  (hρ : IsClosedSubgroup ρ) (f : RationalSchwartzSpace hK hPK ρ)

include hG hi hν hρ in
/-- The radical integrals converge for every actual semistandard parabolic. -/
theorem integrable_semistandard_radical (q : SemistandardSpectralIndex i)
    (muU : Measure (radical q)) [muU.IsHaarMeasure] (x y : rationalPoints G) :
    Integrable (fun u : radical q => f (x * (u : rationalPoints G) * y)) muU := by
  obtain ⟨ξ, hξ, J, hJ, hq⟩ := exists_standard_presentation hG hi q
  subst q
  obtain ⟨K0, hK0o, hK0c, hPK0, hbasis, hcover, hLevi⟩ :=
    exists_constantTermPremises_of_joint jointSpecialCompactBasisExistence hG hi hξ
  obtain ⟨hLcover, hM0⟩ := hLevi J hJ
  have hPKξ := IsIwasawaPair.rationalChangeMinimal hG hi hν hξ hPK
  let f0 : rationalPoints G → ℂ := f
  have hf : f0 ∈ schwartzSubmodule (rationalXi hK hPKξ) (rationalHeight (F := F) ρ) := by
    rw [funext (rationalXi_changeMinimal hG hi hν hξ K.isOpen hK hPK hPKξ)]
    exact Space.coe_mem f
  let measure : Measure (standardUnipotentPoints i ξ J) := muU
  let : measure.IsHaarMeasure := inferInstanceAs muU.IsHaarMeasure
  exact rationalConstantTermEstimate.integrable_mul_mul hG hi hξ hJ hK0o hK0c hbasis hcover
    hLcover hK0o hK0c hPK0 hM0 K.isOpen hK hPKξ hρ measure hf x y

end Langlands.HarishChandraSchwartz.RationalSemistandard.WavePacketPairing
