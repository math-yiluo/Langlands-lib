import Langlands.Endoscopy.Generic.QuotientOrbits
import Langlands.Endoscopy.Tempered.OrbitalTransferStatement

/-! # A comparison of character germs from orbit geometry and coset tests -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Generic
open Tempered MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation Filter Whittaker
open MulAction

universe g h i j v w o p k l r s u

namespace GermModel
variable {F : Type} [Field F] [CharZero F] [ValuativeRel F]
  [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {ψ : UnitaryAdditiveCharacter F}
  {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure]
  {I : Type i} {π : CharacterFamily.{g,i,v} G I} {O : Type o} [Fintype O]
  (A : GermModel.{g,i,v,o,k} ψ μ π O)

/-- A closed invariant fiber exhausted by the orbits of the expansion,
with relatively open regular orbits and quotient Haar integrals. -/
def OrbitFiber {b : ℕ} (f : A.Y → Fin b → F) : Prop :=
  let N := f ⁻¹' {f 0}
  Continuous f ∧ (∀ (g : G) y, f (g • y) = f y) ∧
  ∃ z : A.D.K → A.Y,
    N = (⋃ a, orbit G (A.x a)) ∪ ⋃ j, orbit G (z j) ∧
    (∀ a, IsClosed (N \ orbit G (A.x a))) ∧
    (∀ a b, A.x a ∈ orbit G (A.x b) → a = b) ∧
    (∀ a j, A.x a ∉ orbit G (z j)) ∧
    (∀ a, QuotientOrbital μ (A.x a) (A.D.regular a)) ∧
    ∀ j, QuotientOrbital μ (z j) (A.D.lower j)

/-- Individual Whittaker data before the orbit support exclusions. -/
def Lattices (a : O) (U : Subgroup G) (χ : U →* ℂˣ) : Prop :=
  WhittakerLattices.{g,0,0,r} μ U χ ψ A.symm A.nondeg A.dY A.e (A.x a) (A.D.regular a) A.D.dim ∧
  ∀ i, ∀ Ω ℓ : functionals U χ (π.rep i), Ω.val ≠ 0 → ∃ b : ℂ, ℓ = b • Ω
end GermModel

/-- The orbit, lattice and matching inputs give a comparison on the
specified models, with the same factors, and invariant regular measures. -/
def GermGeometryStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (ψ : UnitaryAdditiveCharacter F)
    {G : Type g} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [SigmaCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    {H : Type h} [Group H] [TopologicalSpace H] [NonarchimedeanGroup H]
    [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H] [SigmaCompactSpace H]
    [MeasurableSpace H] [BorelSpace H] (ν : Measure H) [ν.IsHaarMeasure]
    {I : Type i} {J : Type j} (π : CharacterFamily.{g,i,v} G I) (σ : CharacterFamily.{h,j,w} H J)
    {O : Type o} [Fintype O] {P : Type p} [Fintype P]
    (A : GermModel.{g,i,v,o,k} ψ μ π O) (B : GermModel.{h,j,w,p,l} ψ ν σ P)
    [ContinuousSMul G A.Y] [SMulCommClass G F A.Y]
    [ContinuousSMul H B.Y] [SMulCommClass H F B.Y]
    (U : Subgroup G) (χ : U →* ℂˣ) (U' : P → Subgroup H) (χ' : ∀ a, U' a →* ℂˣ)
    (a₀ : O) (forms : WeilData ψ A.β B.β) (Δ : O → ℂ)
    {b b' : ℕ} (f : A.Y → Fin b → F) (f' : B.Y → Fin b' → F)
    {R : Type u} (X : R → OrbitRow μ A.Y) (Z : R → OrbitRow ν B.Y)
    (M : SchwartzBruhat G → SchwartzBruhat H → Prop) (rank : ℕ) (q₀ : R) (c : Fˣ),
    letI := IsModuleTopology.isTopologicalAddGroup F A.Y
    letI := IsModuleTopology.isTopologicalAddGroup F B.Y
    A.OrbitFiber f → B.OrbitFiber f' →
    GermModel.Lattices.{g,i,v,o,k,r} A a₀ U χ →
    (∀ a, GermModel.Lattices.{h,j,w,p,l,s} B a (U' a) (χ' a)) →
    forms.Kottwitz → Δ a₀ = normalizedNilpotentFactor forms.Δw forms.Δopp 1 →
    CosetVolumes X Z →
    CosetIntegrals X Z A.dY.measure (isSelfDualBicharacter_pairingCharacter ψ A.symm A.nondeg)
      B.dY.measure (isSelfDualBicharacter_pairingCharacter ψ B.symm B.nondeg)
      (fourierTransferFactor ψ A.β B.β) →
    Module.finrank F A.Y = A.D.dim + rank → Module.finrank F B.Y = B.D.dim + rank →
    OrbitalNeighborhoods X Z F A.e B.e A.D.dim B.D.dim M →
    Tendsto (fun n : ℕ => ((c : F) ^ 2) ^ n) atTop (𝓝 0) → ‖dilationRadius c‖ < 1 →
    CommonRay X Z A.D.dim B.D.dim q₀ c →
    (X q₀).RegularSlices A.D c Δ → (Z q₀).RegularSlices B.D c (fun _ => 1) →
    (∀ a, InvariantOrbital G (A.x a) (A.D.regular a)) ∧
    (∀ a, InvariantOrbital H (B.x a) (B.D.regular a)) ∧
    ∃ D : GermComparison.{g,h,i,j,v,w,o,p,k,l,r,s} ψ μ ν π σ M U χ O U' χ',
      D.A = A ∧ D.B = B ∧ D.r₀ = a₀ ∧ D.Δ = Δ ∧ D.t = (fun n => (c ^ 2) ^ n) ∧
      HEq D.forms forms ∧ HEq D.L (LieMatches X Z)

end Langlands.Endoscopy.Generic
