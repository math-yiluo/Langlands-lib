import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRadialCharacter
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitDirections
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallRealTests
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallComplexLine

/-! # The two orientations of a split classical wall -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical.PinnedPath

open Langlands.RealReductive ClassicalTits ClassicalWeight ClassicalAdjoint LiftScalar
open Langlands.LocalFactor.Archimedean Langlands.Weil.Archimedean
open SmoothModel SmoothModel.Wall.RealKernel SmoothModel.Wall.ComplexKernel
open SmoothModel.WeylLift SmoothModel.WeylLift.CompactLabel
open ArchimedeanFactors RelativeGrading
open scoped _root_.Matrix Classical NNReal

variable {n : ℕ} {κ : Kind} {K E : Type*} [RCLike K] [RCLike E]
  [IsModuleTopology ℝ (Matrix (Coord κ n) (Coord κ n) K)]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup (Matrix (Coord κ n) (Coord κ n) K) G}
  {S U V : ParabolicPair R} {L M N : Levi κ n} {p q : Signed n} {F : Frame κ n E G}
  {a : WeylLift S U} {b : WeylLift U V} {w : WeylLift S V}
  (Z : PinnedPath L M N p q F a b w) (H : Paths L M N p q)
  (h : L.splitCenter = ⊤) {α : Lattice n} (hα : α ∈ positive κ n)
  (hβ : restrict L α ∈ H.P.P₁) (ht : Twist.split.Fits L)

local notation "β₀" => restrict L α
local notation "h₁" => le_of_eq H.weights.first

include h hα hβ

/-- A sign character and its inverse describe the two oriented wall spectra. -/
def SignPair (v : RealWeil → ℂ) (d : ℕ+) (plus minus : WallSpectrum) : Prop :=
  ∃ (χ : RealCharacterData) (hχ : χ.exponent = 0) (hi : χ.inverse.exponent = 0),
    (∀ x : RealWeil, (χ.character (RealWeil.abelianCoordinate x) : ℂ) = v x) ∧
    plus = signSpectrum d χ hχ ∧ minus = signSpectrum d χ.inverse hi

/-- An angular character and its inverse describe the two oriented wall spectra. -/
def AngularPair (v : ComplexWeil → ℂ) (d : ℕ+) (plus minus : WallSpectrum) : Prop :=
  ∃ (χ : ComplexCharacterData) (hχ : χ.exponent = 0) (hi : χ.inverse.exponent = 0),
    (∀ z : ComplexWeil, (χ.character z : ℂ) = v z) ∧
    plus = angularSpectrum d χ hχ ∧ minus = angularSpectrum d χ.inverse hi

section Real

variable (φ : ClassicalAdjoint.Parameter L .split component) (hφ : φ.Bounded)
  (u : ℝˣ) (m : ℝ≥0) (hm : 0 < m)

local notation "D" => Z.grading H 1
local notation "B" => realBlocks H.P Z.hL h₁ ht φ hφ u m hm
local notation "Ξ" => RelativeGrading.spectrum D B

theorem real_sign_spectrum (hr : ∀ z : ComplexWeil, (z : ℂ) = (‖(z : ℂ)‖ : ℂ) →
    φ.rootValue α (RealWeil.ofComplex z) = 1) :
    SignPair (φ.rootValue α) ((D).degree β₀)
      ((Ξ).standard.blocks ((D).weights.dir β₀))
      ((Ξ).standard.blocks (-((D).weights.dir β₀))) := by
  obtain ⟨χ, hχ, hc⟩ := real_single Z.hL h₁ hβ ht φ hφ h
  have hz := (real_radial Z.hL h₁ ht h hα hβ φ hφ hc).mpr hr
  have hi : χ.inverse.exponent = 0 := by change -χ.exponent = 0; rw [hz, neg_zero]
  refine ⟨χ, hz, hi, real_character Z.hL h₁ ht h hα hβ φ hφ hc, ?_⟩
  have hp := ((D).weights.start β₀ (Finset.mem_union_left _ hβ)).mp hβ
  have hd : ((D).weights.dir β₀) ∈ S.rootDirections.roots := ((labeling S).chamber (baseLabel S)).subset hp
  have he : (Ξ).standard.blocks ((D).weights.dir β₀) = signSpectrum ((D).degree β₀) χ hz := by
    change ((Ξ).blocks ((D).weights.dir β₀)).standard = _
    rw [Z.grading_singleton H 1 h hβ (B)]
    change WallSpectrum.standard ⟨[((D).degree β₀, WallBlock.real u m hm
      (realModelAt Z.hL h₁ ht φ hφ β₀))]⟩ = _
    rw [hc]
    rfl
  exact ⟨he, by rw [(Ξ).standard.blocks_neg _ hd, he]; rfl⟩

end Real

section Complex

variable (φ : ClassicalAdjoint.Parameter L .split (1 : ComplexWeil →ₜ* ℂˣ))
  (hφ : φ.Bounded) (u : ℂˣ) (m : ℝ≥0) (hm : 0 < m)

local notation "D" => Z.grading H complexDegree
local notation "B" => complexBlocks H.P Z.hL h₁ ht φ hφ u m hm
local notation "Ξ" => RelativeGrading.spectrum D B

theorem complex_angular_spectrum (hr : ∀ z : ComplexWeil, (z : ℂ) = (‖(z : ℂ)‖ : ℂ) →
    φ.rootValue α z = 1) :
    AngularPair (φ.rootValue α) ((D).degree β₀)
      ((Ξ).standard.blocks ((D).weights.dir β₀))
      ((Ξ).standard.blocks (-((D).weights.dir β₀))) := by
  obtain ⟨χ, hχ, hc⟩ := complex_single Z.hL h₁ hβ ht φ hφ h
  have hz := (complex_radial Z.hL h₁ ht h hα hβ φ hφ hc).mpr hr
  have hi : χ.inverse.exponent = 0 := by change -χ.exponent = 0; rw [hz, neg_zero]
  refine ⟨χ, hz, hi, complex_character Z.hL h₁ ht h hα hβ φ hφ hc, ?_⟩
  have hp := ((D).weights.start β₀ (Finset.mem_union_left _ hβ)).mp hβ
  have hd : ((D).weights.dir β₀) ∈ S.rootDirections.roots := ((labeling S).chamber (baseLabel S)).subset hp
  have he : (Ξ).standard.blocks ((D).weights.dir β₀) = angularSpectrum ((D).degree β₀) χ hz := by
    change ((Ξ).blocks ((D).weights.dir β₀)).standard = _
    rw [Z.grading_singleton H complexDegree h hβ (B)]
    change WallSpectrum.standard ⟨[((D).degree β₀, WallBlock.complex u m hm
      (complexModelAt Z.hL h₁ ht φ hφ β₀))]⟩ = _
    rw [hc]
    rfl
  exact ⟨he, by rw [(Ξ).standard.blocks_neg _ hd, he]; rfl⟩

end Complex
end Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical.PinnedPath
