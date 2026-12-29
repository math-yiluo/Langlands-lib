import Langlands.Stabilization.Local.WeightedPadic.RationalWeightedCharacter

/-! # The twisted weighted character from cofinal levels -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Topology

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral GMFamily
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe u v w r

/-- Arbitrarily small levels carry regular blocks with ambient invariance on
their regular sets and comparison with every block at every parameter. -/
def RationalChambers.HasCofinalWeights
    {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {X M : SourceSpace F} {L : SourceLevi X M}
    {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    {e : Weighted.HeightImage M.α ≃+ Λ}
    {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
    {R : Finset B} {a : Submodule ℝ B} (C : RationalChambers L e R a)
    (τ : TemperedOmega.{u} M) : Prop :=
  ∀ U ∈ 𝓝 (1 : rationalPoints X.G),
    ∃ (N : OpenSubgroup (rationalPoints X.G)) (D : C.Block τ) (S : Set (RealTorus Λ)),
      (N : Set _) ⊆ U ∧ C.IsWeightBlock τ N D S ∧
      (∀ s ∈ S, ∀ t, C.Ambient t → D.J (s + t) = D.J s ∧ D.opp (s + t) = D.opp s) ∧
      ∀ N' D' S', C.IsWeightBlock τ N' D' S' → ∀ (x : D.H) (y : D'.H), D.incl x = D'.incl y →
        ∀ s, D.incl (D.weight s x) = D'.incl (D'.weight s y)

/-- The full weight and character laws for one chamber system with cofinal weights. -/
def CofinalWeightedCharacterStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {L : SourceLevi X M} {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    {e : Weighted.HeightImage M.α ≃+ Λ}
    {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
    {R : Finset B} {a : Submodule ℝ B} (C : RationalChambers L e R a),
    FullLattice Λ → AdmissibleCharacter X →
    (∀ τ : TemperedOmega.{u} M, C.HasCofinalWeights τ) →
    (∀ τ : TemperedOmega.{u} M, (∃! W, C.IsWeight τ W) ∧
      ∀ W, C.IsWeight τ W → C.WeightLaws τ W) ∧
    (∃! J : RationalFamily.{u} X M Λ, C.IsWeightedFamily J) ∧
    ∀ J : RationalFamily.{u} X M Λ, C.IsWeightedFamily J →
      RationalChambers.CharacterLaws.{u,v,w} L e J

#check RationalChambers.HasCofinalWeights
#check CofinalWeightedCharacterStatement

end Langlands.Stabilization.Local.WeightedPadic
