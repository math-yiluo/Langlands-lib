import Langlands.Representation.RealReductive.Vogan.RealParabolicCoinductionExact
import Langlands.Representation.RealReductive.Vogan.RealParabolicInductionAdjoint
import Langlands.Representation.RealReductive.Vogan.CoinductionZeroCohomology
import Langlands.Representation.RealReductive.Vogan.CoinductionDegreeZero

/-!
# The real parabolic comparison on a witnessed resolution

The termwise right adjoint of an injective resolution of the normalized
coefficient resolves the Harish-Chandra module of normalized induction.
-/

open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair

namespace Langlands.RealReductive.ParabolicPair

universe u v w z

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  (σ : HilbertRepresentation.{v, max u v w} P.zeroLeviSubgroup) (ν : P.ComplexDual)
  (I : ModuleCochainComplex.{v, u, max u v w} P.realParabolicPair)
  (J : ModuleCochainComplex.{v, u, max u v w} R.harishChandraPair)

/-- Every witnessed termwise right adjoint complex of a resolution of the
normalized inducing coefficient is an injective resolution of ordinary
normalized induction on Harish-Chandra vectors. -/
def RealParabolicInductionDerivedStatement : Prop :=
  let W := P.realParabolicCoefficient (realParabolicInducingHC.{u, v, max u w} P σ) ν
  let V := realParabolicInducedHC.{u, v, max u w} P σ ν
  IsAdmissibleLC σ.action P.zeroLevi.maximalCompact →
    I.IsInjectiveResolution W → I.IsRightAdjointComplex P.realParabolicPairInclusion J →
    J.IsInjectiveResolution V ∧ J.IsCohomology 0 V

theorem realParabolicInductionDerived : P.RealParabolicInductionDerivedStatement σ ν I J := by
  intro hAdmissible hI hIJ
  let W := P.realParabolicCoefficient (realParabolicInducingHC.{u, v, max u w} P σ) ν
  let V := realParabolicInducedHC.{u, v, max u w} P σ ν
  obtain ⟨c, hc⟩ := realParabolicInductionAdjoint.{u, v, max u w} P σ ν hAdmissible
  have hZero : J.IsCohomology 0 V :=
    coinductionZeroCohomology P.realParabolicPairInclusion W V c I J hc hI hIJ
  have hJInj (n : ℕ) : (J.term n).IsInjective := by
    obtain ⟨ε, hε, _⟩ := hIJ
    exact (hε n).injective (hI.1 n)
  have hExact := realParabolicCoinductionExact.{u, v, max v w} P I J hIJ hI.2.choose_spec.2.2.2
  exact ⟨ModuleCochainComplex.isInjectiveResolution_of_cohomology_zero hJInj hExact hZero, hZero⟩

/-- The positive-degree cohomology on any such witnessed exact complex is zero. -/
theorem realParabolicCohomology_succ_subsingleton
    (hIJ : I.IsRightAdjointComplex P.realParabolicPairInclusion J)
    (hI : ∀ n, LinearMap.range (I.d n) = LinearMap.ker (I.d (n + 1)))
    {n : ℕ} {H : ModuleRep.{v, u, z} R.harishChandraPair} (hH : J.IsCohomology (n + 1) H) :
    Subsingleton H.Space := by
  obtain ⟨p, hpSurj, hpKer, _, _⟩ := hH
  have hExact := realParabolicCoinductionExact.{u, v, max v w} P I J hIJ hI n
  have hZero (y : H.Space) : y = 0 := by
    obtain ⟨x, rfl⟩ := hpSurj y
    apply LinearMap.mem_ker.mp
    rw [hpKer]
    change x.val ∈ LinearMap.range (J.d n)
    rw [hExact]
    exact x.prop
  exact ⟨fun x y => (hZero x).trans (hZero y).symm⟩

#check RealParabolicInductionDerivedStatement

end Langlands.RealReductive.ParabolicPair
