import Langlands.Endoscopy.Generic.GermGeometry
import Langlands.Endoscopy.Tempered.ConnectedRemovalStatement
import Langlands.Endoscopy.Tempered.InducedWhittakerStatement

/-! # Geometric regular tests for all occurrences of normalized induction -/

noncomputable section
open scoped Classical Topology
namespace Langlands.Endoscopy.Tempered
open MeasureTheory HarmonicAnalysis HarmonicAnalysis.UnitConjugation Filter Whittaker
open Langlands.Endoscopy.Generic Induction

universe g h i j a x v w o p k l r s u

section
variable {F : Type} [Field F] [CharZero F] [ValuativeRel F]
  [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {G : Type g} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  [MeasurableSpace G] [BorelSpace G]
  {H : Type h} [Group H] [TopologicalSpace H] [NonarchimedeanGroup H]
  [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H]
  [MeasurableSpace H] [BorelSpace H]
  {I : Type i} {J : Type j}

/-- Geometric, lattice and coset hypotheses on specified character germs.
The source multiplicity bound is left out. The Gauss sums use the inverse
regular nilpotent factor at the chosen source orbit. -/
structure GermTransfer (ψ : UnitaryAdditiveCharacter F) (μ : Measure G) [μ.IsHaarMeasure]
    (ν : Measure H) [ν.IsHaarMeasure] (π : CharacterFamily.{g,i,x} G I)
    (σ : CharacterFamily.{h,j,w} H J) (M : SchwartzBruhat G → SchwartzBruhat H → Prop)
    (U : Subgroup G) (χ : U →* ℂˣ) (O : Type o) [Fintype O]
    {P : Type p} [Fintype P] (U' : P → Subgroup H) (χ' : ∀ a, U' a →* ℂˣ) where
  A : GermModel.{g,i,x,o,k} ψ μ π O
  B : GermModel.{h,j,w,p,l} ψ ν σ P
  [act : ContinuousSMul G A.Y]
  [linear : SMulCommClass G F A.Y]
  [act' : ContinuousSMul H B.Y]
  [linear' : SMulCommClass H F B.Y]
  a₀ : O
  source : WhittakerLattices.{g,0,0,r} μ U χ ψ A.symm A.nondeg A.dY A.e (A.x a₀)
    (A.D.regular a₀) A.D.dim
  target : ∀ a, GermModel.Lattices.{h,j,w,p,l,s} B a (U' a) (χ' a)
  forms : WeilData ψ A.β B.β
  kottwitz : forms.Kottwitz
  Δ : O → ℂ
  orbit : Δ a₀ = normalizedNilpotentFactor forms.Δw forms.Δopp 1
  b : ℕ
  b' : ℕ
  f : A.Y → Fin b → F
  f' : B.Y → Fin b' → F
  fiber : A.OrbitFiber f
  fiber' : B.OrbitFiber f'
  R : Type u
  X : R → OrbitRow μ A.Y
  Z : R → OrbitRow ν B.Y
  volumes :
    letI := IsModuleTopology.isTopologicalAddGroup F A.Y
    letI := IsModuleTopology.isTopologicalAddGroup F B.Y
    CosetVolumes X Z
  integrals :
    letI := IsModuleTopology.isTopologicalAddGroup F A.Y
    letI := IsModuleTopology.isTopologicalAddGroup F B.Y
    CosetIntegrals X Z A.dY.measure (isSelfDualBicharacter_pairingCharacter ψ A.symm A.nondeg)
      B.dY.measure (isSelfDualBicharacter_pairingCharacter ψ B.symm B.nondeg) (Δ a₀)⁻¹
  rank : ℕ
  dim : Module.finrank F A.Y = A.D.dim + rank
  dim' : Module.finrank F B.Y = B.D.dim + rank
  matching : OrbitalNeighborhoods X Z F A.e B.e A.D.dim B.D.dim M
  q₀ : R
  c : Fˣ
  small : Tendsto (fun n : ℕ => ((c : F) ^ 2) ^ n) atTop (𝓝 0)
  radius : ‖dilationRadius c‖ < 1
  ray : CommonRay X Z A.D.dim B.D.dim q₀ c
  slices : (X q₀).RegularSlices A.D c Δ
  slices' : (Z q₀).RegularSlices B.D c (fun _ => 1)
end

/-- Construct the comparison and realize its regular tests for every splitting
from the Levi bound, without a separate bound for source occurrences. -/
def InducedGermStatement : Prop :=
  ∀ {F : Type} [Field F] [CharZero F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] (ψ : UnitaryAdditiveCharacter F)
    {G : Type g} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [SigmaCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    [μ.Regular] [μ.IsMulRightInvariant]
    {L : Type g} [Group L] [TopologicalSpace L]
    (P : Subgroup G) (q : P →* L) (δ : SmoothCharacter ℂ P)
    (U : Subgroup G) (χ : U →* ℂˣ) (N : Subgroup L) (ξ : N →* ℂˣ),
    InducedWhittaker.Cells P q δ U χ N ξ →
    ∀ {J : Type j} [Fintype J] (ρ : CharacterFamily.{g,j,v} L J) (W : L ≃* L),
    (∀ b, IsSmooth ((ρ.rep b).comp q)) →
    (∀ b, Nontrivial (functionals N ξ (ρ.rep b)) →
      Module.finrank ℂ (functionals N ξ (ρ.rep b)) = 1) →
    let R := fixedInduction P q δ ρ W
    ∀ (D : ∀ b, Splitting.{g,max g v,x,i} (R b))
      {H : Type h} [Group H] [TopologicalSpace H] [NonarchimedeanGroup H]
      [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H] [SigmaCompactSpace H]
      [MeasurableSpace H] [BorelSpace H] (ν : Measure H) [ν.IsHaarMeasure]
      [ν.Regular] [ν.IsMulRightInvariant]
      {A : Type a} [Fintype A] (σ : CharacterFamily.{h,a,w} H A)
      (M : SchwartzBruhat G → SchwartzBruhat H → Prop)
      {O : Type o} [Fintype O] {B : Type p} [Fintype B]
      (U' : B → Subgroup H) (χ' : ∀ b, U' b →* ℂˣ)
      (T : GermTransfer.{g,h,max j i,a,x,w,o,p,k,l,r,s,u} ψ μ ν
        (occurrenceFamily D) σ M U χ O U' χ'),
    fourierTransferFactor ψ T.A.β T.B.β * T.Δ T.a₀ = 1 ∧
    ∃ E : GermComparison.{g,h,max j i,a,x,w,o,p,k,l,r,s} ψ μ ν
      (occurrenceFamily D) σ M U χ O U' χ',
      E.A = T.A ∧ E.B = T.B ∧ E.r₀ = T.a₀ ∧ E.Δ = T.Δ ∧
      E.t = (fun n => (T.c ^ 2) ^ n) ∧ HEq E.forms T.forms ∧
      HEq E.L (LieMatches T.X T.Z) ∧ ∃ C C', E.Realized C C'

end Langlands.Endoscopy.Tempered
