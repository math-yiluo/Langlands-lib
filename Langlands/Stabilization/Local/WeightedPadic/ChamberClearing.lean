import Langlands.Stabilization.Local.WeightedPadic.BlockAssembly

/-! # Clearing common rank-one factors on the twisted unitary torus -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral GMFamily
open WeightedReal.RegularWeight
open scoped Endoscopy.SimultaneousTransfer.PointInstances

universe u v r

/-- A Laurent presentation with denominator nonvanishing on the entire torus.
The equality is only required on the specified set. -/
def PoleFreeOn {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    {V : Type*} [AddCommGroup V] [Module ℂ V] (S : Set (RealTorus Λ)) (f : RealTorus Λ → V) : Prop :=
  ∃ (p : Λ →₀ V) (q : Λ →₀ ℂ), (∀ t, laurent q (fun x => phase x t) ≠ 0) ∧
    ∀ s ∈ S, laurent p (fun x => phase x s) = laurent q (fun x => phase x s) • f s

/-- On one part of the fixed space, remove a scalar factor from both standard
operators. The resulting mixed products and inverse return scalar are regular. -/
def RationalChambers.ClearedPart
    {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
    {L : SourceLevi X M} {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    {e : Weighted.HeightImage M.α ≃+ Λ}
    {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
    {R : Finset B} {a : Submodule ℝ B} (C : RationalChambers L e R a) (τ : TemperedOmega.{u} M)
    (D : C.Block τ) (S : Set (RealTorus Λ)) (T : D.H →L[ℂ] D.H) : Prop :=
  ∃ r : Finset B → RealTorus Λ → ℂ,
    (∀ s ∈ S, ∃ f : B → ℝ → ℂ, (∀ α ∈ R, f α 0 = 1 ∧ DifferentiableAt ℝ (f α) 0) ∧
      ∀ᶠ l in 𝓝 (0 : StrongDual ℝ a), ∀ P ∈ parabolics R a,
        r P (s + C.shift l) = r P s * ∏ α ∈ R, if α ∈ P then f α (l (restrictedRoot a α)) else 1) ∧
    ∀ P ∈ parabolics R a, ∃ (U : RealTorus Λ → D.H →L[ℂ] D.K P)
        (V : RealTorus Λ → D.K P →L[ℂ] D.H) (m : RealTorus Λ → ℂ),
      PoleFreeOn S U ∧ PoleFreeOn S V ∧ PoleFreeOn S m ∧ (∀ s ∈ S, r P s ≠ 0) ∧
      ∀ s ∈ S, ∀ t ∈ S,
        let W := (D.opp s P 0).comp ((D.J t P 0).comp T)
        W = (r P s * r P t) • (V s).comp (U t) ∧
        ∀ z ∈ S, m z • (product a (D.J z) (D.opp z) P 0 * W) = (r P z)^2 • W

/-- A finite decomposition with possibly different rank-one factors on
its parts. No agreement of the return scalars across the parts is required. -/
def ChamberClearingStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {X M : SourceSpace F}
    {L : SourceLevi X M} {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
    {e : Weighted.HeightImage M.α ≃+ Λ}
    {B : Type r} [NormedAddCommGroup B] [InnerProductSpace ℝ B] [FiniteDimensional ℝ B]
    {R : Finset B} {a : Submodule ℝ B} (C : RationalChambers L e R a) (τ : TemperedOmega.{u} M),
    FullLattice Λ → ∀ N D S, C.HasStandardPairs τ N D S →
    ∃ (n : ℕ) (T : Fin n → D.H →L[ℂ] D.H), ∑ i, T i = 1 ∧ ∀ i, C.ClearedPart τ D S (T i)

/-- Rank-one clearing suffices for removal of the unitary poles of the weight. -/
def ClearingReductionStatement : Prop :=
  ChamberClearingStatement.{u,v,r} → UnitaryWeightStatement.{u,v,r}

#check PoleFreeOn
#check RationalChambers.ClearedPart
#check ChamberClearingStatement
#check ClearingReductionStatement

end Langlands.Stabilization.Local.WeightedPadic
