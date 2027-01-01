import Langlands.Endoscopy.GenericIntertwining.ArchimedeanComplexPrincipal
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanPrincipalSigns

/-! # Complex normalized products from a single inner principal realization -/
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

open CentralBlocks ClassicalPinned

namespace ArchimedeanClassical

variable {n : ℕ} {κ : Kind}

/-- Evaluation of the diagonal character on all cocharacters at minus one. -/
def complexSigns (d : Fin n → ComplexCharacterData) : Lattice n →+ Additive ℂˣ :=
  torusOf (torusValue (dataCharacter d) (-1))

theorem complexSigns_block {C : Levi κ n} (ht : Twist.split.Fits C)
    (d : Fin n → ComplexCharacterData) (i : Fin n) :
    ((complexSigns d (block C i)).toMul : ℂ) =
      ((torusAdjoint C (dataCharacter d)).blockMatrix i (-1)).det := by
  obtain ⟨g, hg, hb, hu, he⟩ := torusAdjoint_triangularAt C (dataCharacter d) (-1)
  have h := det_blockClass (torusAdjoint C (dataCharacter d)) (-1) hg hb hu (restrict C (axis i))
  rw [sum_weight_block ht (by decide) i, he] at h
  exact h.symm

namespace PinnedPath

open RelativeGrading
variable {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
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
  (c : ComplexPrincipal.{v,l,r} Z₁ d f B σ)

include Z h c in
theorem complex_signs : LatticeAction F σ C (complexSigns d) := by
  have hf : LatticeAction F₁ (P.refinementCoefficient A c.τ) L (complexSigns d) := by
    refine (c.circle (-1) (by simp)).blockAction.lattice Z₁.frame.faithful ?_
    intro i _
    rw [complexSigns, block_full h, torusOf_axis]
    rfl
  exact hf.descend Z.frame Z₁.frame Z.sourceBasis Z₁.sourceBasis Z.root.matrices
    (by rw [h]; exact le_top) c.graph

include Z h c htC in
theorem complex_block_action :
    BlockAction F σ C (fun i => ((torusAdjoint C (dataCharacter d)).blockMatrix i (-1)).det) :=
  (Z.complex_signs Z₁ h d c).blocks (fun i _ => complexSigns_block htC d i)

local notation "g" => SplitMatrices.along c.identity Z₁.root.matrices
local notation "hg" => SplitMatrices.Spans.along c.identity (Z₁.root.spans Z₁.shape)
local notation "φ" => torusAdjoint C (dataCharacter d)
local notation "φ₀" => torusAdjoint C (dataCharacter (Z.centeredData d))
local notation "hu₀" => centeredData_unitary Z d g h hg hu
local notation "W" => complexBlocks J.P Z.hL (le_of_eq J.weights.first) htC
  φ (torusAdjoint_bounded C hu) u m hm
local notation "W₀" => complexBlocks J.P Z.hL (le_of_eq J.weights.first) htC
  φ₀ (torusAdjoint_bounded C hu₀) u m hm
local notation "𝒟" => RelativeGrading.spectrum (Z.grading J complexDegree) (W₀)
local notation "hr" => ne_of_gt (RootSpectrum.complexLebesgueScale_pos u)
local notation "I₁" => RootSpectrum.pinnedAt (𝒟) 1 B hr a Z.ha
local notation "I₂" => RootSpectrum.pinnedAfter (𝒟) 1 B hr a Z.ha b Z.hb
local notation "I₃" => RootSpectrum.pinnedAt (𝒟) 1 B hr w Z.hw

include H ht in
set_option maxHeartbeats 1800000 in
theorem complex_principal_normalized (hi : σ.IsIrreducible) (hσ : σ.IsUnitary)
    (hc : B.CartanPaired) (hs : (m : ℝ) = ‖(u : ℂ)‖) :
    NormalizedProductsAt σ (torusExponent P d) J.P J.T (fun _ => 1) W
      (Z.shift complexDegree) I₁ I₂ I₃ := by
  exact Z.complex_normalized d J htC (g) h (hg) hu u m hm B hr hi hσ hc hs
    (Z.complex_centered_tests J Z₁ H h ht htC d hu u m hm c hi hσ)
    (Z.complex_block_action Z₁ h htC d c)

end PinnedPath
end ArchimedeanClassical
end Langlands.Endoscopy.GenericIntertwining
