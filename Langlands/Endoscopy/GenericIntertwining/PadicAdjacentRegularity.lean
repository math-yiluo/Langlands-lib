import Langlands.Endoscopy.GenericIntertwining.PadicAdjacentAxis
import Langlands.Endoscopy.GenericIntertwining.HeightWallAdjoint

/-! # Adjacent normalization from block heights and adjoints -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.LocalFactor Langlands.LocalFactor.CommonClosure
open Langlands.LocalFactor.CommonClosureWeilDeligne
open ClassicalTits ClassicalWeight ArthurNormalization MeasureTheory
open scoped Classical

universe u v g y t w l e f

/-- For each adjacent ordered pair, the kernel of one wall coordinate kills
both the radical heights and the exponents on both sides of the separating Levi. -/
def ArthurNormalization.AdjacentHeightWalls {G : Type g} [Group G] [TopologicalSpace G]
    [LocallyCompactSpace G] [NonarchimedeanGroup G] {η : Type w} {ι : Type t} [Fintype ι]
    (std : η → Parabolic G) (M K : Subgroup G) (H : M →* Multiplicative (ι → ℤ))
    {k : Kind} {n : ℕ} {B : Type l} [Field B]
    (A : Frame k n B G) (L : Levi k n) (wt : ι → Lattice n) : Prop :=
  ∀ P ∈ parabolicsWithLevi std M, ∀ Q ∈ parabolicsWithLevi std M,
    ∀ T : Subgroup G, separatingLevis std M P Q = {T} →
      ∃ b : (ι → ℂ) →L[ℂ] ℂ, P.HeightWall Q K H b ∧
        ∀ β ∈ leviWeights A L T (P.P ⊓ T) ∪ leviWeights A L T (Q.P ⊓ T),
          ∀ δ, b δ = 0 → blockExponent wt β δ = 0

/-- On each adjacent pair, compare the unnormalized round trip with the
product of scalars. At imaginary parameters require adjointness and equal
scalar norms along a dense set of real directions, on points accumulating
at the base point. The inner product spaces are fixed as the direction varies. -/
def SameLeviFamily.AdjacentLineTests {G : Type g} [Group G] [TopologicalSpace G]
    [LocallyCompactSpace G] [NonarchimedeanGroup G] {M : Subgroup G}
    {V : Type y} [AddCommGroup V] [Module ℂ V] {ι : Type t} [Fintype ι]
    (K : Subgroup G) (S : Set (LeviParabolic M)) (d : LeviParabolic M → LeviParabolic M → ℕ)
    (ρ : Representation ℂ M V) (H : M →* _root_.Multiplicative (ι → ℤ)) (q : ℝ)
    (J : ∀ s, SameLeviFamily M (unramifiedTwist ρ H q s))
    (r : (ι → ℂ) → LeviParabolic M → LeviParabolic M → ℂ)
    (h : ∀ P ∈ S, P.HeightData K H) : Prop :=
  ∀ P, ∀ hp : P ∈ S, ∀ Q, ∀ hq : Q ∈ S, d P Q = 1 →
    (∃ U : Set (ι → ℂ), IsOpen U ∧ Dense U ∧ ∀ s ∈ U,
      ∀ x, J s Q P (J s P Q x) = (r s Q P * r s P Q) • x) ∧
    (Nonempty ι → ∀ t : ι → ℂ, (∀ i, (t i).re = 0) →
      ∃ (E : Type e) (_ : NormedAddCommGroup E) (_ : InnerProductSpace ℂ E)
        (F : Type f) (_ : NormedAddCommGroup F) (_ : InnerProductSpace ℂ F),
        Dense {a : ι → ℝ | let σ := fun z : ℂ => t + z • fun i => (a i : ℂ)
          let π := unramifiedTwist ρ H q
          let X := (h P hp).picture ρ q σ
          let Y := (h Q hq).picture ρ q σ
          ∃ (i : P.toParabolic.sections (π (σ 0)) →ₗ[ℂ] E)
            (j : Q.toParabolic.sections (π (σ 0)) →ₗ[ℂ] F), Function.Injective j ∧
            CompactTesting.AdjointTests i j (X.operator Y (fun z => J (σ z) P Q))
              (Y.operator X (fun z => J (σ z) Q P)) (fun z => r (σ z) P Q)
                (fun z => r (σ z) Q P)})

/-- Sufficient conditions for the adjacent normalization used in the
p-adic gallery argument. In at most one variable the wall condition drops out. -/
def PadicAdjacentRegularityStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} {E : Extension F}
    {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] {V : Type y} [AddCommGroup V] [Module ℂ V]
    {ι : Type t} [Fintype ι] {η : Type w} (std : η → Parabolic G) (M : Subgroup G)
    {k : Kind} {n : ℕ} {B : Type l} [Field B]
    (C : Conventions.{u,v} F E) (A : Frame k n B G) (L : Levi k n) (wt : ι → Lattice n)
    (pair : Weight n → Pair.{u,v} F E)
    (cont : ∀ β, (pair β).toFiniteRepresentation.IsContinuous)
    (K : Subgroup G) (ρ : Representation ℂ M V) (H : M →* Multiplicative (ι → ℤ)) (q : ℝ)
    [∀ P Q : LeviParabolic M, MeasurableSpace (WeylQuotient P.N Q.N 1)]
    (μ : ∀ P Q : LeviParabolic M, Measure (WeylQuotient P.N Q.N 1))
    (J : ∀ s, SameLeviFamily M (unramifiedTwist ρ H q s)),
    let S := parabolicsWithLevi std M
    let d := chamberDistance std M
    let r := normalizingFactor std M C (frameWeightData A L wt pair cont)
    IsClosed (M : Set G) → IsOpen (H.ker : Set M) → IsSmooth ρ →
    SameLeviFamily.MeromorphicOn K S (unramifiedTwist ρ H q) J →
    SameLeviFamily.RealizesOn S (unramifiedTwist ρ H q) μ J →
    ∀ h : ∀ P ∈ S, P.HeightData K H,
    (Nontrivial ι → AdjacentHeightWalls std M K H A L wt) →
    SameLeviFamily.AdjacentLineTests.{g,y,t,e,f} K S d ρ H q J r h →
    SameLeviFamily.AdjacentNormalization K S d (unramifiedTwist ρ H q) J r

end Langlands.Endoscopy.GenericIntertwining
