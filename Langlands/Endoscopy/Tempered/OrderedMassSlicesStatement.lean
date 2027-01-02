import Langlands.Endoscopy.Tempered.OrderedLieClassesStatement
import Langlands.Endoscopy.Tempered.RationalGermSlicesStatement
import Langlands.Endoscopy.Tempered.OrdinarySliceMassStatement

/-! # Regular mass slices for an ordered ordinary diagram -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.Tempered
open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open HarmonicAnalysis HarmonicAnalysis.UnitConjugation LieTrace LieTrace.OrdinaryContext
open LieKernel KernelRows Generic Filter
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie LieKernel.Instances
open scoped NNReal _root_.Topology

universe i₀ i₁ i₂ o₀ o₁ o₂ d₀ d₁ d₂

set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

/-- The regular slices and their Cartan masses, with the incidence criterion
valid on the entire rational orbit of each germ representative. -/
def IncidentMassSlices {F : Type} [NontriviallyNormedField F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] {ψ : UnitaryAdditiveCharacter F}
    (P : Kernel G ψ) (A : OrbitRow P.dg.val (Space G)) (u : Space G → rationalPoints G)
    {I : Type i₀} {O : Type o₀} (D : CharacterGerm.{i₀,0,o₀,d₀} I (Space G) O)
    (N : O → Space G) (t : Fˣ) (m : Fin A.count → ℝ≥0) : Prop :=
  ∃ J : O → Fin A.count,
    (∀ r z, (∃ g : rationalPoints G, g • z = N r) → ∀ j,
      z ∈ closure (Set.range (fun p : ℕ × rationalPoints G =>
        (t ^ 2) ^ p.1 • (p.2⁻¹ • (A.term j).x))) ↔ j = J r) ∧
    MassSlices P A u D t J (fun j => (m j : ℂ))

/-- A single ordered diagram gives three regular rows with masses independent
of the contracting scalar. Each row uses its own kernel and its own germ. -/
def OrderedMassSlicesStatement : Prop :=
  ∀ {F K : Type} [NontriviallyNormedField F] [ValuativeRel F] [IsNonarchimedeanLocalField F]
    [CharZero F] [Field K] [Algebra F K] [IsAlgClosure F K]
    {G H L R : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffineHom H.X.hom] [IsAffineHom L.X.hom] [IsAffineHom R.X.hom]
    [LocallyOfFiniteType G.X.hom] [LocallyOfFiniteType H.X.hom]
    [LocallyOfFiniteType L.X.hom] [LocallyOfFiniteType R.X.hom]
    {C : OrdinaryContext K G G H} {D : OrdinaryData G H},
    OrdinaryGeometry C D → C.HasPinnedDualGroups → (∀ g, C.twist g = g) →
    IsConnectedReductive L → IsConnectedReductive R →
    ∀ (p : H ⟶ L) (q : H ⟶ R) (e : Space H ≃L[F] (Space L × Space R)),
    (∀ z, e z = (Lie.targetMapLinear p F z, Lie.targetMapLinear q F z)) →
    ∀ {ψ : UnitaryAdditiveCharacter F} (P : Kernel G ψ) (A : Kernel L ψ) (B : Kernel R ψ)
      (hp : LieTrace.Converges P) (ha : LieTrace.Converges A) (hb : LieTrace.Converges B)
      (hX : ∀ i j, Regular G ((ordinarySource K D).point i j))
      (hY : ∀ i j, Regular L ((factorLeft K D e).point i j))
      (hZ : ∀ i j, Regular R ((factorRight K D e).point i j))
      (u : Space G → rationalPoints G) (v : Space L → rationalPoints L)
      (w : Space R → rationalPoints R)
      {I₀ : Type i₀} {I₁ : Type i₁} {I₂ : Type i₂}
      {O₀ : Type o₀} {O₁ : Type o₁} {O₂ : Type o₂}
      (D₁ : CharacterGerm.{i₀,0,o₀,d₀} I₀ (Space G) O₀)
      (D₂ : CharacterGerm.{i₁,0,o₁,d₁} I₁ (Space L) O₁)
      (D₃ : CharacterGerm.{i₂,0,o₂,d₂} I₂ (Space R) O₂)
      (N : O₀ → Space G) (N₁ : O₁ → Space L) (N₂ : O₂ → Space R),
    StableRowSlices (K := K) ψ P.dg.val P.pairing u D₁ N →
    StableRowSlices (K := K) ψ A.dg.val A.pairing v D₂ N₁ →
    StableRowSlices (K := K) ψ B.dg.val B.pairing w D₃ N₂ →
    ∀ (i : FactorIndex K D e) {x : Space G}, C.Diagram i.1.y x →
    let X := rows P hp (ordinarySource K D) hX i.1
    let Y := rows A ha (factorLeft K D e) hY i
    let Z := rows B hb (factorRight K D e) hZ i
    ∃ (m : Fin X.count → ℝ≥0) (m₁ : Fin Y.count → ℝ≥0) (m₂ : Fin Z.count → ℝ≥0),
    ∀ t : Fˣ, ‖(t : F)‖ < 1 →
      Tendsto (fun n : ℕ => ((t : F) ^ 2) ^ n) atTop (𝓝 0) ∧ ‖dilationRadius t‖ < 1 ∧
      IncidentMassSlices P X u D₁ N t m ∧ IncidentMassSlices A Y v D₂ N₁ t m₁ ∧
      IncidentMassSlices B Z w D₃ N₂ t m₂

end Langlands.Endoscopy.Tempered
