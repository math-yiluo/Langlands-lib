import Langlands.Endoscopy.Generic.GermGeometry
import Langlands.Endoscopy.Tempered.WhittakerRayStatement
import Langlands.Endoscopy.Tempered.DiscriminantRayStatement

/-! # The classical sign in a comparison of character germs -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Generic
open Tempered MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation Filter
open LocalClassField LocalFactor.PadicAbelian

universe g h i j v w o p k l r s u

/-- A Lie bracket on the given vector space of a character expansion. -/
structure GermBracket (F Y : Type) [Field F] [AddCommGroup Y] [Module F Y] where
  b : Y →ₗ[F] Y →ₗ[F] Y
  alt : ∀ x, b x x = 0
  jacobi : ∀ x y z, b x (b y z) = b (b x y) z + b y (b x z)

namespace GermBracket
variable {F Y : Type} [Field F] [AddCommGroup Y] [Module F Y] (L : GermBracket F Y)

/-- Keep the original additive structure. -/
abbrev ring : LieRing Y where
  bracket x y := L.b x y
  add_lie x y z := by rw [map_add, LinearMap.add_apply]
  lie_add x y z := (L.b x).map_add y z
  lie_self := L.alt
  leibniz_lie := L.jacobi

/-- Keep the original module structure. -/
abbrev algebra : letI := L.ring; LieAlgebra F Y :=
  letI := L.ring
  { toModule := inferInstance, lie_smul := fun t x y => (L.b x).map_smul t y }
end GermBracket

/-- Derive the comparison with sign one from splitting slices, the classical
trace forms, the spectral epsilon factor and simultaneous square shifts. -/
def CalibratedGermsStatement : Prop :=
  ∀ {p₀ : ℕ} [Fact p₀.Prime] {F : PadicField.{0} p₀} (T : F.TopologicalData),
    letI : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p₀) F.Carrier
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    ∀ (ψ : UnitaryAdditiveCharacter F.Carrier) (dF : SelfDualHaar T ψ)
    {G : Type g} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [SigmaCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    {H : Type h} [Group H] [TopologicalSpace H] [NonarchimedeanGroup H]
    [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H] [SigmaCompactSpace H]
    [MeasurableSpace H] [BorelSpace H] (ν : Measure H) [ν.IsHaarMeasure]
    {I : Type i} {J : Type j} (π : CharacterFamily.{g,i,v} G I) (σ : CharacterFamily.{h,j,w} H J)
    {O : Type o} [Fintype O] {P : Type p} [Fintype P]
    (A : GermModel.{g,i,v,o,k} ψ μ π O) (B : GermModel.{h,j,w,p,l} ψ ν σ P)
    [ContinuousSMul G A.Y] [SMulCommClass G F.Carrier A.Y]
    [ContinuousSMul H B.Y] [SMulCommClass H F.Carrier B.Y]
    (U : Subgroup G) (χ : U →* ℂˣ) (U' : P → Subgroup H) (χ' : ∀ a, U' a →* ℂˣ)
    (a₀ : O)
    {b b' : ℕ} (f : A.Y → Fin b → F.Carrier) (f' : B.Y → Fin b' → F.Carrier)
    {R : Type u} (X : R → OrbitRow μ A.Y) (Z : R → OrbitRow ν B.Y)
    (M : SchwartzBruhat G → SchwartzBruhat H → Prop) (rank : ℕ) (q₀ : R) (c : F.Carrierˣ)
    (L : GermBracket F.Carrier A.Y) (L' : GermBracket F.Carrier B.Y)
      {V₁ V₂ : Type}
      [AddCommGroup V₁] [Module F.Carrier V₁] [FiniteDimensional F.Carrier V₁]
      [TopologicalSpace V₁] [IsModuleTopology F.Carrier V₁]
      [AddCommGroup V₂] [Module F.Carrier V₂] [FiniteDimensional F.Carrier V₂]
      [TopologicalSpace V₂] [IsModuleTopology F.Carrier V₂]
      (β₁ : LinearMap.BilinForm F.Carrier V₁) (β₂ : LinearMap.BilinForm F.Carrier V₂)
      (C C₁ C₂ : CartanLines F.Carrier), ClassicalTriple A.β β₁ β₂ C C₁ C₂ →
      ∀ e : B.Y ≃ₗ[F.Carrier] V₁ × V₂,
      (∀ x y, B.β x y = β₁ (e x).1 (e y).1 + β₂ (e x).2 (e y).2) →
      ∀ {W W₁ W₂ : Type}
        [AddCommGroup W] [Module ℂ W] [FiniteDimensional ℂ W]
        [AddCommGroup W₁] [Module ℂ W₁] [FiniteDimensional ℂ W₁]
        [AddCommGroup W₂] [Module ℂ W₂] [FiniteDimensional ℂ W₂]
        (τ : Module.End ℂ W) (τ₁ : Module.End ℂ W₁) (τ₂ : Module.End ℂ W₂),
      TorusAction C τ → TorusAction C₁ τ₁ → TorusAction C₂ τ₂ →
      ∀ {Q Q' : Type} (Δ : Outer.WhittakerFactors Q Q'),
      (Δ.epsilon : ℂ) = spectralTate T ψ dF C.a τ /
        (spectralTate T ψ dF C₁.a τ₁ * spectralTate T ψ dF C₂.a τ₂) →
    ∀ (Λ : O → ℂ) (t : Fin (X q₀).count → Q) (δ : Fin (X q₀).count → Q')
      (w : Fin (X q₀).count → ℂ),
    let X₀ := (X q₀).withWeights (fun j => w j * splittingWeight Δ (t j) (δ j))
    let Λ' := fun a => (Δ.epsilon : ℂ) * Λ a
    (∀ j, ((X q₀).term j).weight = w j * Δ.weight (t j) (δ j)) →
    X₀.RegularSlices A.D c Λ → Λ a₀ = 1 →
    letI := IsModuleTopology.isTopologicalAddGroup F.Carrier A.Y
    letI := IsModuleTopology.isTopologicalAddGroup F.Carrier B.Y
    A.OrbitFiber f → B.OrbitFiber f' →
    GermModel.Lattices.{g,i,v,o,k,r} A a₀ U χ →
    (∀ a, GermModel.Lattices.{h,j,w,p,l,s} B a (U' a) (χ' a)) →
    CosetVolumes X Z →
    CosetIntegrals X Z A.dY.measure (isSelfDualBicharacter_pairingCharacter ψ A.symm A.nondeg)
      B.dY.measure (isSelfDualBicharacter_pairingCharacter ψ B.symm B.nondeg)
      (fourierTransferFactor ψ A.β B.β) →
    Module.finrank F.Carrier A.Y = A.D.dim + rank → Module.finrank F.Carrier B.Y = B.D.dim + rank →
    OrbitalNeighborhoods X Z F.Carrier A.e B.e A.D.dim B.D.dim M →
    Tendsto (fun n : ℕ => ((c : F.Carrier) ^ 2) ^ n) atTop (𝓝 0) → ‖dilationRadius c‖ < 1 →
    (letI := L.ring
     letI := L.algebra
     letI := L'.ring
     letI := L'.algebra
     ∀ᶠ n : ℕ in atTop, ∃ q, (X q₀).SquareShift (X q) A.D.dim (c ^ n) ∧
       (Z q₀).SquareShift (Z q) B.D.dim (c ^ n)) →
    (Z q₀).RegularSlices B.D c (fun _ => 1) →
    (∀ a, InvariantOrbital G (A.x a) (A.D.regular a)) ∧
    (∀ a, InvariantOrbital H (B.x a) (B.D.regular a)) ∧
    ∃ D : GermComparison.{g,h,i,j,v,w,o,p,k,l,r,s} ψ μ ν π σ M U χ O U' χ',
      D.A = A ∧ D.B = B ∧ D.r₀ = a₀ ∧ D.Δ = Λ' ∧ D.t = (fun n => (c ^ 2) ^ n) ∧
      HEq D.L (LieMatches X Z) ∧ fourierTransferFactor ψ D.A.β D.B.β * D.Δ D.r₀ = 1

end Langlands.Endoscopy.Generic
