import Langlands.Endoscopy.GenericIntertwining.ArchimedeanFibreMatch
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCenteredProduct
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanFieldQuotient

/-! # Complex principal data and wall tests in every chamber -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.RealReductive Langlands.Weil.Archimedean
open Langlands.LocalFactor.Archimedean (ComplexCharacterData)
open ClassicalTits ClassicalWeight ClassicalAdjoint LiftScalar ArchimedeanFactors
open SmoothModel SmoothModel.Wall SmoothModel.WeylLift SmoothModel.WeylLift.CompactLabel
open ComplexClassical
open scoped _root_.Matrix Classical NNReal Pointwise

universe v l r

/-- Changing only the outer regular element leaves the split and Levi
identifications of the refinement unchanged. -/
def SmoothModel.WeylLift.refinementAt {𝔸 G : Type*} [Ring 𝔸] [Algebra ℝ 𝔸]
    [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] [Group G]
    [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
    {P S : ParabolicPair R} {A : ParabolicPair P.zeroLevi} (f : WeylLift (P.refinement A) S)
    (X : P.splitPart) : WeylLift ((P.lexChamber X).refinement A) S where
  rep := f.rep
  levi := f.levi
  split := f.split
  conjM := f.conjM
  conjA := f.conjA

namespace ArchimedeanClassical.PinnedPath

open RelativeGrading

variable {n : ℕ} {κ : Kind} {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [IsModuleTopology ℝ (Matrix (Coord κ n) (Coord κ n) ℂ)]
  {R : RealReductiveGroup (Matrix (Coord κ n) (Coord κ n) ℂ) G}
  {P Q U S T V : ParabolicPair R} {A : ParabolicPair P.zeroLevi}
  {L M N C C' C'' : Levi κ n} {p q p' q' : Signed n} {F F₁ : Frame κ n ℂ G}
  {a : WeylLift P Q} {b : WeylLift Q U} {w : WeylLift P U}
  {a₁ : WeylLift S T} {b₁ : WeylLift T V} {w₁ : WeylLift S V}
  (Z : PinnedPath C C' C'' p q F a b w) (J : Paths C C' C'' p q)
  (Z₁ : PinnedPath L M N p' q' F₁ a₁ b₁ w₁) (H : Paths L M N p' q')
  (h : L.splitCenter = ⊤) (ht : Twist.split.Fits L) (htC : Twist.split.Fits C)
  (d : Fin n → ComplexCharacterData) (hu : IsUnitary (dataCharacter d))
  (u : ℂˣ) (m : ℝ≥0) (hm : 0 < m) {f : WeylLift (P.refinement A) S}
  {B : RootBases P} {σ : HilbertRepresentation.{v,l} P.zeroLeviSubgroup}

/-- A single inner principal representation and its geometric comparison to
an absolute model. The principal parameter and the circle action are given
by the original characters. -/
structure ComplexPrincipal (f : WeylLift (P.refinement A) S) (B : RootBases P)
    (σ : HilbertRepresentation.{v,l} P.zeroLeviSubgroup) where
  identity : f.rep = 1
  even : RootModel.EvenEntries L R
  τ : HilbertRepresentation.{v,r} A.zeroLeviSubgroup
  unitary : τ.IsUnitary
  irreducible : τ.IsIrreducible
  graph : PrincipalGraph P.zeroLevi σ (A.normalizedInduction τ (torusExponent A d))
  circle : ∀ z : ℂˣ, ‖z.val‖ = 1 → TorusAction F₁ (P.refinementCoefficient A τ) L z
    (fun i => ((d i).character z : ℂ))
  bases : ∀ X : P.splitPart, RootBases ((P.lexChamber X).refinement A)
  vectors : ∀ X, Set.range B.vector ⊆ Set.range (bases X).vector
  charts : ∀ X, Z₁.root.ComplexChartsAt (f.refinementAt X) F₁ (bases X)

variable (c : ComplexPrincipal.{v,l,r} Z₁ d f B σ)

local notation "g" => SplitMatrices.along c.identity Z₁.root.matrices
local notation "hg" => SplitMatrices.Spans.along c.identity (Z₁.root.spans Z₁.shape)
local notation "d₀" => Z.centeredData d
local notation "hu₀" => centeredData_unitary Z d g h hg hu
local notation "φ" => torusAdjoint L (dataCharacter (d₀))
local notation "ψ" => torusAdjoint C (dataCharacter (d₀))
local notation "𝒟" => RelativeGrading.spectrum (Z.grading J complexDegree)
  (complexBlocks J.P Z.hL (le_of_eq J.weights.first) htC (ψ) (torusAdjoint_bounded C hu₀) u m hm)

include h ht c in
private theorem centered_circle (z : ℂˣ) (hz : ‖z.val‖ = 1) :
    TorusAction F₁ (P.refinementCoefficient A c.τ) L z
      (fun i => ((φ).blockMatrix i z).det) := by
  have he : (fun i => ((φ).blockMatrix i z).det) = (fun i => ((d i).character z : ℂ)) := by
    funext i
    rw [torusAdjoint_det ht h]
    exact congrArg Units.val (Z.centeredData_unit d i z hz)
  rw [he]
  exact c.circle z hz

include H ht in
set_option maxHeartbeats 2000000 in
theorem complex_principal_walls :
    RootSpectrum.PrincipalWalls.{0,v,l,r} (𝒟) B (NNReal.sqrt 2) σ := by
  intro X Y δ hδ _ hc
  let f' := f.refinementAt X
  have hf' : f'.rep = 1 := c.identity
  obtain ⟨hx, ho⟩ := Z.centeredData_forms d (g) h (hg)
  have hg' : PrincipalGraph P.zeroLevi σ
      (A.normalizedInduction c.τ (torusExponent A (d₀))) := by
    rw [hx]
    exact c.graph
  let E := Z₁.angularAt H ht (φ) (torusAdjoint_bounded L hu₀) u m hm f'
  refine ⟨⟨A, c.τ, c.unitary, c.irreducible, torusExponent A (d₀), hg',
    c.bases X, c.vectors X, E, Z₁.angularAt_trace H ht (φ) _ u m hm f',
    Or.inr ⟨rfl, ?_⟩, ?_⟩⟩
  · exact Z₁.angularAt_roots H ht (φ) (torusAdjoint_bounded L hu₀) u m hm f' hf' c.even
      (c.charts X) (Z.centered_circle Z₁ h ht d c) h
  · exact Z.matches_torus_at J Z₁ H h ht htC (d₀) hu₀ u m hm f' hf' c.even ho hδ hc

include H ht in
set_option maxHeartbeats 1200000 in
theorem complex_centered_tests (hi : σ.IsIrreducible) (hσ : σ.IsUnitary) :
    (𝒟).WallTests B (RootSpectrum.complexLebesgueScale u) σ := by
  have he : RootSpectrum.complexLebesgueScale u = RootSpectrum.complexScale u * NNReal.sqrt 2 := by
    unfold RootSpectrum.complexLebesgueScale
    congr 1
    apply NNReal.eq
    rw [Real.coe_sqrt, NNReal.coe_ofNat]
    rfl
  rw [he]
  exact (Z.grading J complexDegree).complex_wallTests Z.hL (le_of_eq J.weights.first) htC (ψ)
    (torusAdjoint_bounded C hu₀) u m hm hi hσ
    (Z.complex_principal_walls J Z₁ H h ht htC d hu u m hm c)

end ArchimedeanClassical.PinnedPath
end Langlands.Endoscopy.GenericIntertwining
