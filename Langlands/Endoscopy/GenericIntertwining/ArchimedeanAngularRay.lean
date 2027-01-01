import Langlands.Endoscopy.GenericIntertwining.ArchimedeanPullSpectrum

/-! # Angular characters and complex charts after a change of chamber -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical

open Langlands.RealReductive Langlands.GroupScheme.SplitExistence Langlands.LinearLieGroup
open Langlands.Weil.Archimedean Langlands.LocalFactor.Archimedean
open ClassicalTits ClassicalWeight ClassicalAdjoint LiftScalar ArchimedeanFactors
open SmoothModel SmoothModel.Wall SmoothModel.Wall.ComplexKernel
open SmoothModel.WeylLift SmoothModel.WeylLift.CompactLabel RelativeGrading
open scoped _root_.Matrix Classical NNReal Pointwise

universe v d

variable {n : ℕ} {κ : Kind} {K E : Type*} [RCLike K] [RCLike E]
  [IsModuleTopology ℝ (Matrix (Coord κ n) (Coord κ n) K)]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup (Matrix (Coord κ n) (Coord κ n) K) G}
  {S T U V : ParabolicPair R} {L M N : Levi κ n} {p q : Signed n}
  {a : WeylLift S U} {b : WeylLift U V} {w : WeylLift S V}

/-- The root maps, real coordinate measures and diagonal values for the
chambers of the source pair, indexed using the fixed level model. -/
def RootModel.ComplexChartsAt (J : RootModel L S) (f : WeylLift T S)
    (F : Frame κ n ℂ G) (B : RootBases T) : Prop :=
  ∀ X Y : T.splitPart, ∀ α ∈ positive κ n ∪ -positive κ n,
    let δ := J.rayAt f α
    δ ∈ (labeling T).pos (chamber X) →
    RootArrangement.Wall ((labeling T).pos (chamber X)) δ →
    (labeling T).pos (chamber Y) = RootArrangement.cross ((labeling T).pos (chamber X)) δ →
    let i := chamber X
    let j := chamber Y
    let v := i.lift.ratio j.lift
    ∃ ι : SL2.G ℂ →ₜ* G, RootMap v (i.lift.split.symm (f.split (J.matrices.eval α))) ι ∧
      ComplexCoordinate v (B.inversionBasis j.lift v) (fun z => ι (sl2Lower z)) ∧
      ComplexCoordinate v.inverseLift (B.inversionBasis i.lift v.inverseLift)
        (fun z => ι (sl2Upper (-z))) ∧
      ∀ z : ℂˣ, ‖z.val‖ = 1 → F.read (ι (sl2Diag z)) = torus κ ℂ α z

namespace PinnedPath

variable {F : Frame κ n E G} (Z : PinnedPath L M N p q F a b w) (H : Paths L M N p q)
  (h : L.splitCenter = ⊤) (ht : Twist.split.Fits L)
  (φ : ClassicalAdjoint.Parameter L .split (1 : ComplexWeil →ₜ* ℂˣ)) (hφ : φ.Bounded)
  (u : ℂˣ) (m : ℝ≥0) (hm : 0 < m) (f : WeylLift T S)

local notation "D" => Z.grading H complexDegree
local notation "𝒲" => complexBlocks H.P Z.hL (le_of_eq H.weights.first) ht
  (Parameter.angularComplex φ) (Parameter.angularComplex_bounded φ hφ) u m hm
local notation "Ξ" => RelativeGrading.spectrum D 𝒲

/-- The fine spectrum retains the unit-circle character. Radial exponents
are evaluated separately on the split part of the inner pair. -/
def angularAt : RootSpectrum T := f.pullSpectrum (Ξ).standard

theorem angularAt_trace : (Z.angularAt H ht φ hφ u m hm f).TraceAxes :=
  f.pullSpectrum_trace (Ξ).standard ((D).axes (𝒲))

include h in
theorem angularAt_line {α : Lattice n} (hα : α ∈ positive κ n ∪ -positive κ n) :
    ∃ (χ : ComplexCharacterData) (hχ : χ.exponent = 0),
      (Z.angularAt H ht φ hφ u m hm f).blocks (Z.root.rayAt f α) =
        angularSpectrum ((D).degree (restrict L α)) χ hχ ∧
      ∀ z : ComplexWeil, ‖(z : ℂ)‖ = 1 → (χ.character z : ℂ) = φ.rootValue α z := by
  have aux {x : Lattice n} (hx : x ∈ positive κ n) :=
    Z.complex_angular_spectrum H h hx (by rw [H.weights.first]; exact RootModel.restrict_positive h hx)
      ht φ.angularComplex (φ.angularComplex_bounded hφ) u m hm (fun _ => φ.angularComplex_radial x)
  simp only [angularAt, pullSpectrum, Z.root.rayAt_inverse Z.hL h f hα]
  rcases Finset.mem_union.mp hα with hp | hn
  · obtain ⟨χ, hχ, _, hv, he, _⟩ := aux hp
    refine ⟨χ, hχ, he, fun z hz => ?_⟩
    rw [hv]
    change φ.rootValue α (complexAngular z) = _
    rw [complexAngular_unit hz]
  · obtain ⟨x, hx, rfl⟩ := Finset.mem_neg.mp hn
    obtain ⟨χ, _, hi, hv, _, he⟩ := aux hx
    rw [Z.root.absoluteRay_neg Z.hL, map_neg, Z.degree_neg H complexDegree]
    refine ⟨χ.inverse, hi, he, fun z hz => ?_⟩
    rw [Parameter.rootValue_neg]
    change ((χ.character z)⁻¹ : ℂˣ).val = _
    rw [Units.val_inv_eq_inv_val, hv]
    change (φ.rootValue x (complexAngular z))⁻¹ = _
    rw [complexAngular_unit hz]

section Charts

variable {F₀ : Frame κ n ℂ G} (Z₀ : PinnedPath L M N p q F₀ a b w)
  {B : RootBases T} {σ : HilbertRepresentation.{v,d} T.zeroLeviSubgroup}

set_option maxHeartbeats 800000 in
/-- The chart hypotheses concern group coordinates. The spectrum and circle
action in the rank-one test follow from the diagonal data. -/
theorem angularAt_roots (hf : f.rep = 1) (hd : RootModel.EvenEntries L R)
    (hc : Z₀.root.ComplexChartsAt f F₀ B)
    (ha : ∀ z : ℂˣ, ‖z.val‖ = 1 → TorusAction F₀ σ L z (fun i => (φ.blockMatrix i z).det))
    (hs : L.splitCenter = ⊤) :
    (Z₀.angularAt H ht φ hφ u m hm f).ComplexRoots B σ := by
  intro X Y δ hδ hw he
  obtain ⟨α, hα, rfl⟩ := (Z₀.root.rayAt_bijOn Z₀.hL hs Z₀.shape hd f).2.2
    (((labeling T).chamber (chamber X)).subset hδ)
  obtain ⟨ι, hι, hl, hu, hz⟩ := hc X Y α hα hδ hw he
  obtain ⟨χ, hχ, hb, hv⟩ := Z₀.angularAt_line H hs ht φ hφ u m hm f hα
  have hax := Z₀.coroot_at hf H hs complexDegree (complexBlocks H.P Z₀.hL
    (le_of_eq H.weights.first) ht φ.angularComplex (φ.angularComplex_bounded hφ) u m hm) hα
  rw [Z₀.root.matrices.along_eval hf (by rw [hs]; trivial)] at hax
  rw [← hax, map_smul] at hι
  refine ⟨⟨_, χ, hχ, hb, ι, hι, hl, hu, fun z h1 => ?_⟩⟩
  rw [hv z h1]
  exact (ha z h1).on_lattice Z₀.frame.faithful ht hs (hz z h1)

end Charts
end PinnedPath
end Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical
