import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallHeisenbergFrame
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallHeisenbergLine
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallRealRoot

/-! # A multipliable wall from two exponential frames -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall

open Langlands.RealReductive Langlands.LinearLieGroup ArchimedeanFactors WeylLift
open _root_.MeasureTheory _root_.MeasureTheory.Measure
open private RealRootData.laws from Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallRealRoot
open ComplexKernel (SU)
open Heisenberg (Frame)

universe u v d

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {P Q S : ParabolicPair R} {w : WeylLift P Q} {H : P.splitPart}
  {B : RootBases S} {a : WeylLift S P} {b : WeylLift S Q}
  {σ : HilbertRepresentation.{v,d} P.zeroLeviSubgroup} {D : WallSpectrum}

/-- The two frames of a multipliable root, their compact factorizations, one dilation,
and the compatible parameter on the plane and the center. -/
structure HeisenbergRootData (w : WeylLift P Q) (B : RootBases S) (a : WeylLift S P)
    (b : WeylLift S Q) (σ : HilbertRepresentation.{v,d} P.zeroLeviSubgroup)
    (D : WallSpectrum) (H : P.splitPart) where
  rep : w.rep = 1
  grade : ℕ+
  weight : ℤ
  parity : Fin 2
  even : Even (weight + 1 - (parity.val : ℤ))
  spectrum : D = Heisenberg.spectrum grade weight parity
  compact : SU →ₜ* R.maximalCompact
  lower : Frame w
  upper : Frame w.inverseLift
  source : lower.Factors B b compact ((2 * (grade.val : ℝ)) • H) σ weight
  target : upper.Factors B a compact (-w.split.symm ((2 * (grade.val : ℝ)) • H)) (w.act σ) weight
  dilates : upper.Dilates B a ((2 * (grade.val : ℝ)) • H)

namespace HeisenbergRootData

variable (c : HeisenbergRootData w B a b σ D H)

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

variable [MeasurableSpace w.domain] [BorelSpace w.domain]
  [MeasurableSpace w.inverseLift.domain] [BorelSpace w.inverseLift.domain]
  {α : Module.Dual ℝ P.splitPart}

include c in
set_option maxHeartbeats 1400000 in
theorem tests (hi : σ.IsIrreducible) (hu : σ.IsUnitary) (hd : P.IsTraceDual α H)
    (hn : w.inversions.Nonempty) (hl : ∀ β ∈ w.inversions, β ∈ ℝ ∙ α) :
    HasLineTests w σ (B.rootVolume 1 b w) (B.rootVolume 1 a w.inverseLift) D H := by
  obtain ⟨L,T,j,j',hT⟩ := exists_refinements c.rep hd hn hl
  have hs : ∀ X : T.splitPart, (X : 𝔸) ∈ ℝ ∙ (((2 * (c.grade.val : ℝ)) • H : P.splitPart) : 𝔸) := by
    intro X
    rw [Submodule.coe_smul_of_tower, Submodule.span_singleton_smul_eq
      (isUnit_iff_ne_zero.mpr (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr c.grade.pos.ne')))]
    exact hT X
  obtain ⟨hμ, fμ⟩ := RealRootData.laws B b w
  obtain ⟨hη, fη⟩ := RealRootData.laws B a w.inverseLift
  obtain ⟨hp, hq⟩ := j.rho_of_difference j' c.rep hs (by norm_num : (0 : ℝ) < 2)
    (c.dilates.difference rfl hη)
  have ha := P.zeroLevi.isAdmissible_of_isIrreducible_isUnitary σ hi hu
  let A := w.continuationOfIrreducible hi hu hμ w.hasOppositeRepresentatives
  let C := w.inverseLift.continuationOfIrreducible (w.act_isIrreducible hi)
    (fun g => hu (w.levi g)) hη w.inverseLift.hasOppositeRepresentatives
  rw [c.spectrum]
  exact Heisenberg.AngleChart.hasLineTests c.grade (c.source.angleChart hp) (c.target.angleChart hq)
    A C (c.rep.symm ▸ R.maximalCompact.one_mem) c.even hu ha

include c in
set_option maxHeartbeats 1200000 in
theorem normalize (hi : σ.IsIrreducible) (hu : σ.IsUnitary) (hd : P.IsTraceDual α H)
    (hn : w.inversions.Nonempty) (hl : ∀ β ∈ w.inversions, β ∈ ℝ ∙ α)
    (ha : a.rep = 1) (hb : b.rep = 1) (hc : B.CartanPaired) :
    HasNormalization w σ (B.rootVolume 1 b w) (B.rootVolume 1 a w.inverseLift) D H hu := by
  obtain ⟨L,T,j,j',hT⟩ := exists_refinements c.rep hd hn hl
  have hH : H ≠ 0 := by
    intro h
    obtain ⟨β, hβ⟩ := hn
    obtain ⟨x, hx⟩ := Submodule.mem_span_singleton.mp (hl β hβ)
    have he : α = 0 := by
      ext Y
      rw [← hd Y, h, Submodule.coe_zero]
      simp [traceForm]
    exact hβ.1.1.1 (by rw [← hx, he, smul_zero])
  exact B.normalize_of_tests 1 a b j j' c.rep one_ne_zero ha hb hc hu
    (P.zeroLevi.isAdmissible_of_isIrreducible_isUnitary σ hi hu) hH hT hd hl (c.tests hi hu hd hn hl)

end HeisenbergRootData
end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall
