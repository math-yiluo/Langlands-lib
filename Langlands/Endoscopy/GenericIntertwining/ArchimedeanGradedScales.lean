import Langlands.Endoscopy.GenericIntertwining.ArchimedeanRelativeIntegral
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallReduced

/-! # Change of additive character on graded classical walls -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.RealReductive Langlands.Weil.Archimedean
open LiftScalar ClassicalTits ClassicalWeight ClassicalAdjoint ArchimedeanFactors
open SmoothModel SmoothModel.WeylLift SmoothModel.WeylLift.CompactLabel
open scoped Classical NNReal

theorem ArchimedeanFactors.WallBlock.AtScale.dual {r : ℝ≥0} {b : WallBlock}
    (h : b.AtScale r) : b.dual.AtScale r := by
  cases b <;> exact h

universe u v b d

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {S : ParabolicPair R} {j k : CompactLabel S}

/-- A common additive-character scale on all terms of all root directions. -/
def SmoothModel.RootSpectrum.AtScale (D : RootSpectrum S) (r : ℝ≥0) : Prop :=
  ∀ α ∈ S.rootDirections.roots, ∀ t ∈ (D.blocks α).terms, t.2.AtScale r

theorem LiftScalar.Path.Rays.graded_atScale {V : Type*} [AddCommGroup V] [DecidableEq V]
    {P : Path V} (a : P.Rays (labeling S) (baseLabel S) j k)
    (B : V → ℕ+ × WallBlock) (s : Module.Dual ℝ S.splitPart → ℝˣ) {r : ℝ≥0}
    (hs : ∀ β ∈ P.P₁, (B β).2.AtScale r) :
    (a.graded B s).AtScale r := by
  have pos : ∀ α ∈ (labeling S).pos (baseLabel S),
      ∀ t ∈ ((a.graded B s).blocks α).terms, t.2.AtScale r := by
    intro α hα
    rw [a.graded_blocks B s hα]
    intro t ht
    obtain ⟨β, hβ, rfl⟩ := List.mem_map.mp ht
    obtain ⟨hm, he⟩ := Finset.mem_filter.mp (Finset.mem_toList.mp hβ)
    exact hs β ((a.start β hm).mpr (he.symm ▸ hα))
  intro α hα
  by_cases hp : α ∈ (labeling S).pos (baseLabel S)
  · exact pos α hp
  have hn := (((labeling S).chamber (baseLabel S)).neg_mem hα).mpr hp
  have hd := (a.graded B s).blocks_neg (-α) (S.rootDirections.neg hα)
  rw [neg_neg] at hd
  rw [hd]
  intro t ht
  obtain ⟨z, hz, rfl⟩ := List.mem_map.mp ht
  exact (pos _ hn z hz).dual

namespace ArchimedeanClassical.RelativeGrading

variable {n : ℕ} {κ : Kind} {L : Levi κ n} {P : Path (Weight n)}
  (D : RelativeGrading j k P) (hL : L.Standard) (h₁ : P.P₁ ⊆ positiveWeights L)
  {π : HilbertRepresentation.{v,b} S.zeroLeviSubgroup} {Y : RootBases S} {c : ℝ≥0}

section Real

variable {t : Twist} (ht : t.Fits L) (φ : ClassicalAdjoint.Parameter L t component)
  (hφ : φ.Bounded) (a : ℝˣ) (m : ℝ≥0) (hm : 0 < m)

local notation "𝒲" => realBlocks P hL h₁ ht φ hφ a m hm
local notation "𝒟" => D.spectrum (𝒲)

theorem real_atScale :
    (𝒟).AtScale (RootSpectrum.realScale a) :=
  D.weights.graded_atScale (fun β => (D.degree β, (𝒲) β)) D.scale fun _ _ => rfl

theorem real_wallTests (hi : π.IsIrreducible) (hu : π.IsUnitary)
    (h : RootSpectrum.PrincipalWalls.{u,v,b,d} (𝒟) Y c π) :
    (𝒟).WallTests Y (RootSpectrum.realScale a * c) π :=
  h.wallTests (D.axes _) hi hu (D.real_atScale hL h₁ ht φ hφ a m hm)

end Real

section Complex

variable (ht : Twist.split.Fits L)
  (φ : ClassicalAdjoint.Parameter L .split (1 : ComplexWeil →ₜ* ℂˣ))
  (hφ : φ.Bounded) (a : ℂˣ) (m : ℝ≥0) (hm : 0 < m)

local notation "𝒲" => complexBlocks P hL h₁ ht φ hφ a m hm
local notation "𝒟" => D.spectrum (𝒲)

theorem complex_atScale :
    (𝒟).AtScale (RootSpectrum.complexScale a) :=
  D.weights.graded_atScale (fun β => (D.degree β, (𝒲) β)) D.scale fun _ _ =>
    Real.sq_sqrt (norm_nonneg a.val)

theorem complex_wallTests (hi : π.IsIrreducible) (hu : π.IsUnitary)
    (h : RootSpectrum.PrincipalWalls.{u,v,b,d} (𝒟) Y c π) :
    (𝒟).WallTests Y (RootSpectrum.complexScale a * c) π :=
  h.wallTests (D.axes _) hi hu (D.complex_atScale hL h₁ ht φ hφ a m hm)

end Complex
end ArchimedeanClassical.RelativeGrading
end Langlands.Endoscopy.GenericIntertwining
