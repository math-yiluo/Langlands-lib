import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCorootAxis
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanDirectionCoverage
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitSpectrum
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanTorusAction
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanGradedScales

/-! # Split rank-one tests from classical group coordinates -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical

open Langlands.RealReductive Langlands.GroupScheme.SplitExistence Langlands.LinearLieGroup
open Langlands.Weil.Archimedean Langlands.LocalFactor.Archimedean
open ClassicalTits ClassicalWeight ClassicalAdjoint LiftScalar ArchimedeanFactors
open SmoothModel SmoothModel.Wall SmoothModel.Wall.RealKernel SmoothModel.Wall.ComplexKernel
open SmoothModel.WeylLift SmoothModel.WeylLift.CompactLabel RelativeGrading
open scoped _root_.Matrix Classical NNReal

universe v d

variable {n : ℕ} {κ : Kind} {K E : Type*} [RCLike K] [RCLike E]
  [IsModuleTopology ℝ (Matrix (Coord κ n) (Coord κ n) K)]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup (Matrix (Coord κ n) (Coord κ n) K) G}
  {S U V : ParabolicPair R} {L M N : Levi κ n} {p q : Signed n}

/-- Group coordinates for each signed coroot on a real wall. -/
def RootModel.RealCharts (J : RootModel L S) (F : Frame κ n E G) (B : RootBases S) : Prop :=
  ∀ X Y : S.splitPart, ∀ x : Lattice n, (x ∈ positive κ n ∨ -x ∈ positive κ n) →
    let δ := S.rootRay (J.readsRoots.root (restrict L x))
    δ ∈ (labeling S).pos (chamber X) →
    RootArrangement.Wall ((labeling S).pos (chamber X)) δ →
    (labeling S).pos (chamber Y) = RootArrangement.cross ((labeling S).pos (chamber X)) δ →
    let i := chamber X
    let j := chamber Y
    let w := i.lift.ratio j.lift
    ∃ ι : SL2.G ℝ →ₜ* G, RootMap w (i.lift.split.symm (J.matrices.eval x)) ι ∧
      UnitCoordinate w (B.inversionBasis j.lift w) (ι (sl2Lower 1)) ∧
      UnitCoordinate w.inverseLift (B.inversionBasis i.lift w.inverseLift) (ι (sl2Upper (-1))) ∧
      F.read (ι (sl2Diag (-1 : ℝˣ))) = torus κ E x (-1)

/-- Group coordinates for each signed coroot on a complex wall. -/
def RootModel.ComplexCharts (J : RootModel L S) (F : Frame κ n ℂ G) (B : RootBases S) : Prop :=
  ∀ X Y : S.splitPart, ∀ x : Lattice n, (x ∈ positive κ n ∨ -x ∈ positive κ n) →
    let δ := S.rootRay (J.readsRoots.root (restrict L x))
    δ ∈ (labeling S).pos (chamber X) →
    RootArrangement.Wall ((labeling S).pos (chamber X)) δ →
    (labeling S).pos (chamber Y) = RootArrangement.cross ((labeling S).pos (chamber X)) δ →
    let i := chamber X
    let j := chamber Y
    let w := i.lift.ratio j.lift
    ∃ ι : SL2.G ℂ →ₜ* G, RootMap w (i.lift.split.symm (J.matrices.eval x)) ι ∧
      ComplexCoordinate w (B.inversionBasis j.lift w) (fun z => ι (sl2Lower z)) ∧
      ComplexCoordinate w.inverseLift (B.inversionBasis i.lift w.inverseLift)
        (fun z => ι (sl2Upper (-z))) ∧
      ∀ z : ℂˣ, ‖z.val‖ = 1 → F.read (ι (sl2Diag z)) = torus κ ℂ x z

private theorem matching_volume {Ξ : RootSpectrum S} {r : ℝ≥0}
    (hc : Ξ.standard.CountsWalls)
    (hs : ∀ α ∈ S.rootDirections.roots, ∀ t ∈ (Ξ.blocks α).terms, t.2.AtScale r) :
    Ξ.VolumeMatch r := by
  intro X Y δ ha hw he
  rw [(Ξ.blocks δ).volume_of_scale (hs δ (((labeling S).chamber (chamber X)).subset ha)),
    ← WallSpectrum.coordinates_standard]
  exact congrArg (fun k : ℕ => (r : ℝ) ^ k) (hc X Y δ ha hw he)

namespace PinnedPath

variable {a : WeylLift S U} {b : WeylLift U V} {w : WeylLift S V}
  {σ : HilbertRepresentation.{v,d} S.zeroLeviSubgroup} {B : RootBases S}
  (H : Paths L M N p q) (h : L.splitCenter = ⊤) (ht : Twist.split.Fits L)
  (hd : κ = .even → ∀ i : Coord κ n, HasEntry R i i.rev →
    exponent κ L.level i = exponent κ L.level i.rev)

local notation "h₁" => le_of_eq H.weights.first

include h hd

section Real

variable {F : Frame κ n E G} (Z : PinnedPath L M N p q F a b w)
  (φ : ClassicalAdjoint.Parameter L .split component) (hφ : φ.Bounded)
  (u : ℝˣ) (m : ℝ≥0) (hm : 0 < m)
  (hr : ∀ α ∈ positive κ n, restrict L α ∈ H.P.P₁ → ∀ z : ComplexWeil,
    (z : ℂ) = (‖(z : ℂ)‖ : ℂ) → φ.rootValue α (RealWeil.ofComplex z) = 1)
  (hc : Z.root.RealCharts F B) (ha : BlockAction F σ L φ.realBlockSign)

local notation "D" => Z.grading H 1
local notation "𝒲" => realBlocks H.P Z.hL h₁ ht φ hφ u m hm
local notation "Ξ" => RelativeGrading.spectrum D 𝒲

include hr hc ha

set_option maxHeartbeats 800000 in
theorem real_roots : (Ξ).standard.RealRoots B σ := by
  intro X Y δ hδ hw he
  obtain ⟨α, hα, hβ, hor⟩ := Z.grading_onto H 1 hd
    (((labeling S).chamber (chamber X)).subset hδ)
  obtain ⟨x, hx, hs, hxδ, hdeg⟩ := Z.signed_direction H 1 hβ hor
  have hx' : x ∈ positive κ n ∨ -x ∈ positive κ n := by
    rcases hx with rfl | rfl
    · exact Or.inl hα
    · exact Or.inr (by simpa using hα)
  rw [← hxδ] at hδ hw he
  obtain ⟨ι, hι, hl, hu, hz⟩ := hc X Y x hx' hδ hw he
  have hax := Z.coroot_axis H 1 (𝒲) (chamber X) (x := x) (by rw [h]; trivial) hs
  rw [hxδ, hdeg, Units.val_one, one_mul] at hax
  rw [← hax] at hι
  obtain ⟨t, htz, htσ⟩ := ha.at_j.on_lattice Z.frame.faithful ht h hz
  obtain ⟨χ, hχ, hi, hv, hp, hn⟩ :=
    Z.real_sign_spectrum H h hα hβ ht φ hφ u m hm (hr α hα hβ)
  have hvj := hv RealWeil.j
  rw [RealWeil.abelianCoordinate_j] at hvj
  rcases hx with hpos | hneg
  · subst x
    rw [hxδ] at hp
    refine ⟨⟨_, χ, hχ, hp, ι, hι, hl, hu, t, htz, fun v => ?_⟩⟩
    rw [hvj]
    exact htσ v
  · subst x
    rw [map_neg, (D).weights.neg _ (Finset.mem_union_left _ hβ)] at hxδ
    rw [hxδ] at hn
    refine ⟨⟨_, χ.inverse, hi, hn, ι, hι, hl, hu, t, htz, fun v => ?_⟩⟩
    change σ.action t v = ((χ.character (-1))⁻¹ : ℂˣ).val • v
    rw [htσ, Parameter.rootValue_neg, Units.val_inv_eq_inv_val, hvj]

theorem real_split_tests (hi : σ.IsIrreducible) (hu : σ.IsUnitary) :
    (Ξ).WallTests B (RootSpectrum.realScale u * 1) σ := by
  have hrts : (Ξ).standard.RealRoots B σ :=
    real_roots H h ht hd Z φ hφ u m hm hr hc ha
  have hm' := matching_volume hrts.mixed.counts
    ((D).real_atScale Z.hL h₁ ht φ hφ u m hm)
  exact (Ξ).changeCharacter ((D).axes 𝒲) hm' (hrts.wallTests ((D).axes 𝒲) hi hu)

end Real

section Complex

variable {F : Frame κ n ℂ G} (Z : PinnedPath L M N p q F a b w)
  (φ : ClassicalAdjoint.Parameter L .split (1 : ComplexWeil →ₜ* ℂˣ)) (hφ : φ.Bounded)
  (u : ℂˣ) (m : ℝ≥0) (hm : 0 < m)
  (hr : ∀ α ∈ positive κ n, restrict L α ∈ H.P.P₁ → ∀ z : ComplexWeil,
    (z : ℂ) = (‖(z : ℂ)‖ : ℂ) → φ.rootValue α z = 1)
  (hc : Z.root.ComplexCharts F B)
  (ha : ∀ z : ℂˣ, ‖z.val‖ = 1 → TorusAction F σ L z (fun i => (φ.blockMatrix i z).det))

local notation "D" => Z.grading H complexDegree
local notation "𝒲" => complexBlocks H.P Z.hL h₁ ht φ hφ u m hm
local notation "Ξ" => RelativeGrading.spectrum D 𝒲

include hr hc ha

set_option maxHeartbeats 800000 in
theorem complex_roots : (Ξ).standard.ComplexRoots B σ := by
  intro X Y δ hδ hw he
  obtain ⟨α, hα, hβ, hor⟩ := Z.grading_onto H complexDegree hd
    (((labeling S).chamber (chamber X)).subset hδ)
  obtain ⟨x, hx, hs, hxδ, hdeg⟩ := Z.signed_direction H complexDegree hβ hor
  have hx' : x ∈ positive κ n ∨ -x ∈ positive κ n := by
    rcases hx with rfl | rfl
    · exact Or.inl hα
    · exact Or.inr (by simpa using hα)
  rw [← hxδ] at hδ hw he
  obtain ⟨ι, hι, hl, hu, hz⟩ := hc X Y x hx' hδ hw he
  have hax := Z.coroot_axis H complexDegree (𝒲) (chamber X) (x := x) (by rw [h]; trivial) hs
  rw [hxδ, hdeg] at hax
  rw [← hax] at hι
  obtain ⟨χ, hχ, hi, hv, hp, hn⟩ :=
    Z.complex_angular_spectrum H h hα hβ ht φ hφ u m hm (hr α hα hβ)
  rcases hx with hpos | hneg
  · subst x
    rw [hxδ] at hp
    refine ⟨⟨_, χ, hχ, hp, ι, hι, hl, hu, fun z h1 => ?_⟩⟩
    rw [hv]
    exact (ha z h1).on_lattice Z.frame.faithful ht h (hz z h1)
  · subst x
    rw [map_neg, (D).weights.neg _ (Finset.mem_union_left _ hβ)] at hxδ
    rw [hxδ] at hn
    refine ⟨⟨_, χ.inverse, hi, hn, ι, hι, hl, hu, fun z h1 => ?_⟩⟩
    obtain ⟨t, htz, htσ⟩ := (ha z h1).on_lattice Z.frame.faithful ht h (hz z h1)
    refine ⟨t, htz, fun v => ?_⟩
    change σ.action t v = ((χ.character z)⁻¹ : ℂˣ).val • v
    rw [htσ, Parameter.rootValue_neg, Units.val_inv_eq_inv_val, hv]

theorem complex_split_tests (hi : σ.IsIrreducible) (hu : σ.IsUnitary) :
    (Ξ).WallTests B (RootSpectrum.complexScale u * NNReal.sqrt 2) σ := by
  have hrts : (Ξ).standard.ComplexRoots B σ :=
    complex_roots H h ht hd Z φ hφ u m hm hr hc ha
  have hm' := matching_volume hrts.counts
    ((D).complex_atScale Z.hL h₁ ht φ hφ u m hm)
  exact (Ξ).changeCharacter ((D).axes 𝒲) hm' (hrts.wallTests ((D).axes 𝒲) hi hu)

end Complex
end PinnedPath
end Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical
