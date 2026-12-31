import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCenteredFactors

/-! # Smooth integral products at an imaginary spectral offset -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical

open Langlands.RealReductive ClassicalTits ClassicalWeight LiftScalar ArchimedeanFactors
open SmoothModel SmoothModel.WeylLift SmoothModel.WeylLift.CompactLabel
open scoped _root_.Matrix Classical NNReal Pointwise

universe v l

variable {n : ℕ}

section Offset

variable {K : Type*} [RCLike K] {κ : Kind}
  [IsModuleTopology ℝ (Matrix (Coord κ n) (Coord κ n) K)]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup (Matrix (Coord κ n) (Coord κ n) K) G}
  {P Q U : ParabolicPair R} {a : WeylLift P Q} {b : WeylLift Q U} {w : WeylLift P U}

/-- The three normalizations in coordinates based at the inducing exponent `τ`.
The second family lives on the middle parabolic pair. -/
structure NormalizedProductsAt (σ : HilbertRepresentation.{v,l} P.zeroLeviSubgroup)
    (τ : P.ComplexDual) (D : Path (Weight n)) (T : Path (Lattice n))
    (lam : Lattice n → ℂˣ) (B : Weight n → WallBlock) (s : P.ComplexDual → Weight n →+ ℂ)
    (I : a.IntegralData) (J : b.IntegralData) (L : w.IntegralData) : Prop where
  law : IntegralData.ProductLaw σ I J L
  imaginary : ∀ X, (τ X).re = 0
  first : ∀ ν, I.scalar (ν + τ) = spectralProduct D lam B T.first D.first (s ν)
  second : ∀ μ, J.scalar (μ + a.parameter τ) = spectralProduct D lam B T.second D.second
    (s (a.inverseLift.parameter μ))
  direct : ∀ ν, L.scalar (ν + τ) = spectralProduct D lam B T.direct D.direct (s ν)

namespace NormalizedProductsAt

variable {σ : HilbertRepresentation.{v,l} P.zeroLeviSubgroup}
  {τ : P.ComplexDual} {D : Path (Weight n)} {T : Path (Lattice n)}
  {lam : Lattice n → ℂˣ} {B B₀ : Weight n → WallBlock} {s : P.ComplexDual → Weight n →+ ℂ}
  {I : a.IntegralData} {J : b.IntegralData} {L : w.IntegralData}

theorem of_translation (law : IntegralData.ProductLaw σ I J L)
    (hτ : ∀ X, (τ X).re = 0) (h : SpectralProducts D T lam B₀ s I J L)
    (eqn : ∀ (F : Finset (Lattice n)) {E : Finset (Weight n)}, E ⊆ D.support →
      ∀ ν, spectralProduct D lam B F E (s ν) = spectralProduct D lam B₀ F E (s (ν + τ))) :
    NormalizedProductsAt σ τ D T lam B s I J L := by
  refine ⟨law, hτ, ?_, ?_, ?_⟩
  · intro ν
    rw [h.first]
    exact (eqn T.first (E := D.first) (fun _ hβ => (Finset.mem_filter.mp hβ).1) ν).symm
  · intro μ
    have he : a.inverseLift.parameter (μ + a.parameter τ) = a.inverseLift.parameter μ + τ := by
      change a.parameterEquiv.symm (μ + a.parameterEquiv τ) = a.parameterEquiv.symm μ + τ
      rw [map_add, a.parameterEquiv.symm_apply_apply]
    simp only [h.second, he]
    exact (eqn T.second (E := D.second) (fun _ hβ => (Finset.mem_filter.mp hβ).1) _).symm
  · intro ν
    rw [h.direct]
    exact (eqn T.direct (E := D.direct) (fun _ hβ => (Finset.mem_filter.mp hβ).1) ν).symm

theorem specialize (h : NormalizedProductsAt σ τ D T lam B s I J L)
    {A : a.MeromorphicFamily σ 0} {M : b.MeromorphicFamily (a.act σ) (a.parameter 0)}
    {C : w.MeromorphicFamily σ 0} (hA : I.Normalizes A) (hM : J.Normalizes M)
    (hC : L.Normalizes C) {ν : P.ComplexDual} (hν : ∀ X, (ν X).re = 0)
    (f : P.normalizedInductionSmooth σ (ν + τ)) :
    (C.op (ν + τ) f).val = (M.op (a.parameter (ν + τ)) (A.op (ν + τ) f)).val := by
  apply h.law.imaginary hA hM hC _ f
  intro X
  change (ν X + τ X).re = 0
  rw [Complex.add_re, hν X, h.imaginary X, add_zero]

end NormalizedProductsAt
end Offset

namespace PinnedPath

open Langlands.LocalFactor.Archimedean (ComplexCharacterData)
open RelativeGrading ComplexClassical ClassicalAdjoint

variable {κ : Kind} {C C' C'' : Levi κ n} {p q : Signed n}
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [IsModuleTopology ℝ (Matrix (Coord κ n) (Coord κ n) ℂ)]
  {R : RealReductiveGroup (Matrix (Coord κ n) (Coord κ n) ℂ) G}
  {P Q U : ParabolicPair R} {E : Type*} [RCLike E] {F : Frame κ n E G}
  {a : WeylLift P Q} {b : WeylLift Q U} {w : WeylLift P U}
  (Z : PinnedPath C C' C'' p q F a b w) (d : Fin n → ComplexCharacterData)

local notation "φ" => torusAdjoint C (dataCharacter d)
local notation "φ₀" => torusAdjoint C (dataCharacter (Z.centeredData d))

theorem centered_block_sign (i : Fin n) :
    ((φ₀).blockMatrix i (-1)).det = ((φ).blockMatrix i (-1)).det := by
  rw [← Parameter.angularComplex_block φ₀ i (z := -1) (by simp),
    Z.centeredData_angular d C, Parameter.angularComplex_block φ i (by simp)]

variable (H : Paths C C' C'' p q) (ht : Twist.split.Fits C)
  {A : ParabolicPair P.zeroLevi} {L : Levi κ n} (f : SplitMatrices L (P.refinement A))
  (h : L.splitCenter = ⊤) (hf : f.Spans) (hu : IsUnitary (dataCharacter d))
  (u : ℂˣ) (m : ℝ≥0) (hm : 0 < m) (Y : RootBases P) {r : ℝ≥0} (hr : r ≠ 0)
  {σ : HilbertRepresentation.{v,l} P.zeroLeviSubgroup}

local notation "hu₀" => centeredData_unitary Z d f h hf hu
local notation "W" => complexBlocks H.P Z.hL (le_of_eq H.weights.first) ht
  φ (torusAdjoint_bounded C hu) u m hm
local notation "W₀" => complexBlocks H.P Z.hL (le_of_eq H.weights.first) ht
  φ₀ (torusAdjoint_bounded C hu₀) u m hm
local notation "𝒟" => RelativeGrading.spectrum (Z.grading H complexDegree) (W₀)
local notation "I₁" => RootSpectrum.pinnedAt (𝒟) 1 Y hr a Z.ha
local notation "I₂" => RootSpectrum.pinnedAfter (𝒟) 1 Y hr a Z.ha b Z.hb
local notation "I₃" => RootSpectrum.pinnedAt (𝒟) 1 Y hr w Z.hw

set_option maxHeartbeats 1500000 in
theorem complex_normalized (hi : σ.IsIrreducible) (hσ : σ.IsUnitary) (hc : Y.CartanPaired)
    (hs : (m : ℝ) = ‖(u : ℂ)‖) (tests : (𝒟).WallTests Y r σ)
    (hact : BlockAction F σ C (fun i => ((φ).blockMatrix i (-1)).det)) :
    NormalizedProductsAt σ (torusExponent P d) H.P H.T (fun _ => 1) W
      (Z.shift complexDegree) I₁ I₂ I₃ := by
  have hact₀ : BlockAction F σ C (fun i => ((φ₀).blockMatrix i (-1)).det) := by
    rw [show (fun i => ((φ₀).blockMatrix i (-1)).det) =
        (fun i => ((φ).blockMatrix i (-1)).det) from funext (Z.centered_block_sign d)]
    exact hact
  obtain ⟨law, sp⟩ := Z.complex_product H Y hr hi hσ hc ht φ₀ (torusAdjoint_bounded C hu₀)
    u m hm hs tests hact₀
  exact NormalizedProductsAt.of_translation law ((Z.root.spans Z.shape).torusExponent_re hu)
    sp (Z.centered_spectralProduct d H ht hu hu₀ u m hm)

end PinnedPath
end Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical
