import Langlands.Endoscopy.Weighted.PrimeCount
import Langlands.Endoscopy.Weighted.CoverIntegrability

/-! # Compact support and normalized cosets on a closed Lie orbit -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped ValuativeRel CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted
open GroupScheme MeasureTheory QuotientIntegration MulAction ActionOrbital
open Langlands.AlgebraicGeometry.PointTopology _root_.Topology SimultaneousTransfer Nonstandard
open scoped GroupScheme.Lie.FieldLie RationalLie

universe u
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 12000

attribute [local instance] actualDescentPointTop actualDescentPointMeasurable
  actualDescentPointBorel descentPointGroup actualDescentLieTop actualDescentLieContinuousAdd

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

namespace RationalLie

/-- On a closed adjoint orbit the integral locus is compact modulo the
stabilizer. Smoothness of the integral model suffices here. -/
theorem compact_orbit_lattice {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (M : IntegralModel ↥𝒪[F] F G) (hm : M.IsSmooth) (x : Space G)
    (hc : IsClosed (orbit (rationalPoints G) x)) :
    IsCompact (orbitFunction (rationalPoints G) x id ⁻¹' lattice M) := by
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  have : IsModuleTopology F (Space G) := ⟨rfl⟩
  have : ContinuousSMul F (Space G) := IsModuleTopology.toContinuousSMul F _
  obtain ⟨d, b, _⟩ := UnipotentHaar.exists_basis_lattice M hm
  let e : Space G ≃ₜ (Fin d → F) :=
    { b.equivFun.toEquiv with
      continuous_toFun := IsModuleTopology.continuous_of_linearMap b.equivFun.toLinearMap
      continuous_invFun := IsModuleTopology.continuous_of_linearMap b.equivFun.symm.toLinearMap }
  have : T2Space (Space G) := e.isEmbedding.t2Space
  have : LocallyCompactSpace (Space G) := e.isOpenEmbedding.locallyCompactSpace
  have := adjoint_continuous G
  have : LocallyCompactSpace (rationalPoints G) := rationalPoint_locallyCompactSpace F G
  have : SecondCountableTopology (rationalPoints G) := rationalPoint_secondCountableTopology F G
  exact (closedOrbitEmbedding _ x hc).isCompact_preimage (UnipotentHaar.isCompact_isOpen_lattice M hm).1

end RationalLie

namespace LocalLieFamily
variable {Γ : Type*} [Group Γ] [Finite Γ] {D : BasedDatum}
  {π : UnramifiedQuotient F Γ} {ρ : Γ →* D.datum.Aut} {S : Set D.I}
  {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  {C : LocalLevi π ρ S} {e : V ≃ₗ[ℝ] RealCocharacters D}
  (U : LocalLieFamily C e) (b : RegularParameter π ρ S) (c : (U.family.data b).C)

/-- Closedness in the actual ambient Lie algebra with its module topology. -/
def ClosedOrbit : Prop :=
  let x : RationalLie.Space C.G := (U.family.data b).point c
  IsClosed (MulAction.orbit (rationalPoints C.G) x)

theorem weightedUnit_bound (hc : U.ClosedOrbit b c) :
    ∃ S, IsCompact S ∧ Function.support ((U.family.data b).weightedUnit c) ⊆ S := by
  let x : RationalLie.Space C.G := (U.family.data b).point c
  refine ⟨_, RationalLie.compact_orbit_lattice C.B C.smooth x hc, ?_⟩
  intro q hq
  induction q using Quotient.inductionOn with | h g =>
  let a : rationalPoints C.G := g
  change a⁻¹ • x ∈ RationalLie.lattice C.B
  by_contra hn
  apply hq
  unfold LieSumData.weightedUnit
  apply mul_eq_zero_of_right
  exact Set.indicator_of_notMem hn (fun _ => (1 : ℝ))

/-- The model cosets for an arbitrary choice of the largest compact
subgroup of the stabilizer, independent of its Haar mass. -/
def unitCosets (hc : U.ClosedOrbit b c)
    (T : Subgroup (stabilizer (U.family.data b).G ((U.family.data b).point c)))
    (ht : IsCompact (T : Set (stabilizer (U.family.data b).G ((U.family.data b).point c))))
    (hmax : ∀ J : Subgroup (stabilizer (U.family.data b).G ((U.family.data b).point c)),
      IsCompact (J : Set (stabilizer (U.family.data b).G ((U.family.data b).point c))) → J ≤ T) :
    (U.family.data b).UnitCosets c where
  K := ⟨C.B.integralPoints, C.B.isOpen_integralPoints_localField⟩
  T := T
  compact := C.B.isCompact_integralPoints_localField
  compactT := ht
  maximal := hmax
  right := U.weightedUnit_mul_integral b c
  bound := U.weightedUnit_bound b c hc

/-- The choice provided by the compact normalization of the measures. -/
def standardCosets (hc : U.ClosedOrbit b c) (hs : U.Standard) : (U.family.data b).UnitCosets c :=
  U.unitCosets b c hc (hs b c).choose (hs b c).choose_spec.1 (hs b c).choose_spec.2.1

theorem standardCosets_normalized (hc : U.ClosedOrbit b c) (hs : U.Standard) :
    (U.standardCosets b c hc hs).Normalized (U.family.measures b) where
  separated := rationalPoint_t2Space F C.G
  second := rationalPoint_secondCountableTopology F C.G
  group := RationalLie.groupHaar_self C.B
  centralizer := (hs b c).choose_spec.2.2

end LocalLieFamily
end Langlands.Endoscopy.Weighted
