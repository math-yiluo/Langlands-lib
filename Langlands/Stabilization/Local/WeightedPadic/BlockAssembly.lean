import Langlands.Stabilization.Local.WeightedPadic.BlockComparison

/-! # Wall identities and removal of unitary poles for standard chamber operators -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral GMFamily
open WeightedReal.RegularWeight
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe u v r

/-- The fixed-space and standard-operator conditions, before choosing a Laurent
presentation of the weight. The numerator and denominator of `D` play no role. -/
def RationalChambers.HasStandardPairs
    {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
    {L : SourceLevi X M} {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    {e : Weighted.HeightImage M.α ≃+ Λ}
    {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
    {R : Finset B} {a : Submodule ℝ B} (C : RationalChambers L e R a) (τ : TemperedOmega.{u} M)
    (N : OpenSubgroup (rationalPoints X.G)) (D : C.Block τ) (S : Set (RealTorus Λ)) : Prop :=
  N.toSubgroup ≤ C.baseChart.L.chart.K ∧ FixedBlock C.baseChart e τ N D.incl ∧
  IsOpen S ∧ Dense S ∧ (∀ s ∈ S, ∀ t, C.Ambient t → s + t ∈ S) ∧
  (∀ T, C.StandardPair τ N D S T) ∧
  ∀ T ∉ parabolics R a, ∀ s, D.J s T = 0 ∧ D.opp s T = 0

/-- Adjacent chamber identities for the actual standard operators on fixed spaces. -/
def ChamberWallStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {L : SourceLevi X M} {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    {e : Weighted.HeightImage M.α ≃+ Λ}
    {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
    {R : Finset B} {a : Submodule ℝ B} (C : RationalChambers L e R a) (τ : TemperedOmega.{u} M),
    FullLattice Λ → ∀ N D S, C.HasStandardPairs τ N D S → ∀ s ∈ S,
    ∃ U ∈ 𝓝 (0 : StrongDual ℝ a),
      ∀ P ∈ parabolics R a, ∀ Q ∈ parabolics R a, ∀ v : a, IsAdjacentAlong R a P Q v →
      ∃ (A : D.K P ≃L[ℂ] D.K Q) (Z : (D.H →L[ℂ] D.H)ˣ), ∀ l ∈ U, l v = 0 →
        D.J s Q l = A.toContinuousLinearMap.comp (D.J s P l) ∧
        product a (D.J s) (D.opp s) Q l = product a (D.J s) (D.opp s) P l * (Z : D.H →L[ℂ] D.H)

/-- At any given unitary point the weight admits a Laurent denominator nonzero
there, with the cleared identity on the common regular set. -/
def UnitaryWeightStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {L : SourceLevi X M} {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    {e : Weighted.HeightImage M.α ≃+ Λ}
    {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
    {R : Finset B} {a : Submodule ℝ B} (C : RationalChambers L e R a) (τ : TemperedOmega.{u} M),
    FullLattice Λ → ∀ N D S, C.HasStandardPairs τ N D S →
    (∀ s ∈ S, RegularData R a (D.J s) (D.opp s)) → ∀ t : RealTorus Λ,
      ∃ (p : Λ →₀ (D.H →L[ℂ] D.H)) (q : Λ →₀ ℂ), laurent q (fun x => phase x t) ≠ 0 ∧
        ∀ s ∈ S, laurent p (fun x => phase x s) =
          laurent q (fun x => phase x s) • weight R a (D.J s) (D.opp s)

/-- Assembly of the fixed-space weights from continuation, wall identities and
pointwise removal of poles. -/
def BlockAssemblyStatement : Prop :=
  StandardIntertwiningStatement.{u,v,0,0,0} → ChamberWallStatement.{u,v,r} →
    UnitaryWeightStatement.{u,v,r} → BlockExistenceStatement.{u,v,r}

#check RationalChambers.HasStandardPairs
#check ChamberWallStatement
#check UnitaryWeightStatement
#check BlockAssemblyStatement

end Langlands.Stabilization.Local.WeightedPadic
