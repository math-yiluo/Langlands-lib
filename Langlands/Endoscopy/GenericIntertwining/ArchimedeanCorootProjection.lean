import Langlands.Endoscopy.GenericIntertwining.ArchimedeanComplexRefinement

/-! # Projecting absolute cocharacters to the split part of a coarse wall -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical

open Langlands.RealReductive Langlands.Weil.Archimedean ArchimedeanFactors
open ClassicalTits ClassicalWeight ClassicalAdjoint LiftScalar
open SmoothModel SmoothModel.WeylLift SmoothModel.WeylLift.CompactLabel
open scoped _root_.Matrix Classical NNReal

variable {n : ℕ} {κ : Kind} {L C : Levi κ n} {K : Type*} [RCLike K]
  [IsModuleTopology ℝ (Matrix (Coord κ n) (Coord κ n) K)]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup (Matrix (Coord κ n) (Coord κ n) K) G}
  {P Q U : ParabolicPair R} {A : ParabolicPair P.zeroLevi}

namespace SplitMatrices

variable {g : SplitMatrices C P} (e : ℝˣ)
  {α : Lattice n} {X : A.splitPart} {Y : P.splitPart}
  (he : splitMatrix κ K α = X.val + Y.val)

include he

private theorem trace_outer (y : C.splitCenter) :
    RootSpectrum.traceTwist P (diagonalScale κ K n e) (g.eval y.val) Y =
      (e.val : ℂ) * (dotProduct α y.val : ℤ) := by
  have ho : traceForm X.val (g.eval y.val).val = 0 := by
    obtain ⟨_, h⟩ := P.mem_zeroLevi_lieAlgebra.mp (A.splitPart_le X.property)
    exact ((P.mem_zeroLeviLieAlgebra _).mp h _ (g.eval y.val).property).2
  have hz := diagonalScale_mul κ K e α y.val
  rw [he, ← g.coe_eval y.property, traceForm_add_left, ho, zero_add, traceForm_comm] at hz
  change (((diagonalScale κ K n e).val⁻¹ * traceForm (g.eval y.val).val Y.val : ℝ) : ℂ) = _
  rw [hz]
  push_cast
  rfl

theorem Spans.shift_outer (hs : g.Spans) (ν : P.ComplexDual) :
    (e.val : ℂ) * hs.shift e ν (restrict C α) = ν Y := by
  suffices ∀ z : C.splitCenter →₀ ℂ,
      (e.val : ℂ) * weightShift z (restrict C α) = g.twist e z Y by
    exact (this (hs.lift e ν)).trans (by rw [hs.twist_lift])
  intro z
  rw [weightShift_restrict, g.twist_apply, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro y _
  rw [trace_outer e he y, mul_left_comm]

end SplitMatrices

namespace PinnedPath

section Projection

variable {E : Type*} [RCLike E] {C' C'' : Levi κ n} {p q : Signed n}
  {F : Frame κ n E G} {a : WeylLift P Q} {b : WeylLift Q U} {w : WeylLift P U}
  (Z : PinnedPath C C' C'' p q F a b w) (J : Paths C C' C'' p q)
  (e : ℝˣ) (B : Weight n → WallBlock)

local notation "D" => Z.grading J e
local notation "Ξ" => RelativeGrading.spectrum (D) B

/-- Only the outer coordinate of a refined coroot contributes to the
coarse spectral shift. No centrality in the coarse Levi is required. -/
theorem outer_axis {α : Lattice n} (hs : restrict C α ∈ J.P.support)
    {X : A.splitPart} {Y : P.splitPart}
    (he : splitMatrix κ K α = X.val + Y.val) :
    (e.val * (((D).degree (restrict C α)).val : ℝ)) •
      (Ξ).axis ((D).weights.dir (restrict C α)) = Y := by
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℝ _).mp
  intro f
  rw [map_sub, sub_eq_zero, map_smul, smul_eq_mul]
  apply Complex.ofReal_injective
  rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_natCast, mul_assoc]
  let ν := ParabolicPair.ComplexDual.ofReal P f
  exact (congrArg ((e.val : ℂ) * ·) (Z.axis J e B ν (baseLabel P) hs)).trans
    (SplitMatrices.Spans.shift_outer e he (Z.root.spans Z.shape) ν)

theorem projected_coroot (g : SplitMatrices L (P.refinement A))
    {α : Lattice n} (ha : α ∈ L.splitCenter) (hs : restrict C α ∈ J.P.support) :
    ∃ X : A.splitPart, g.eval α = P.refinementSplitEquiv A
      (X, (e.val * (((D).degree (restrict C α)).val : ℝ)) •
        (Ξ).axis ((D).weights.dir (restrict C α))) := by
  obtain ⟨⟨X, Y⟩, h⟩ := (P.refinementSplitEquiv A).surjective (g.eval α)
  have he : splitMatrix κ K α = X.val + Y.val := by
    rw [← g.coe_eval ha, ← h, P.coe_refinementSplitEquiv]
  exact ⟨X, by rw [Z.outer_axis J e B hs he, h]⟩

end Projection

open RelativeGrading

section Fine

variable {S V T : ParabolicPair R} {E : Type*} [RCLike E]
  {M N : Levi κ n} {p q : Signed n} {F : Frame κ n E G}
  {a : WeylLift S V} {b : WeylLift V T} {w : WeylLift S T}
  (Z : PinnedPath L M N p q F a b w)
  (φ : ClassicalAdjoint.Parameter L .split (1 : ComplexWeil →ₜ* ℂˣ))
  (ν : S.ComplexDual)

/-- Coordinate exponents of the fine parameter on the positive reals. -/
def ComplexRadial : Prop :=
  ∀ (i : Fin n) (t : ℝ), (φ.blockMatrix i (radialUnit t)).det =
    Complex.exp ((t : ℂ) * ν (Z.root.matrices.eval (ClassicalTits.axis i)))

theorem complexRadial_eval (h : L.splitCenter = ⊤) (hr : Z.ComplexRadial φ ν)
    (α : Lattice n) (t : ℝ) :
    φ.rootValue α (radialUnit t) = Complex.exp ((t : ℂ) * ν (Z.root.matrices.eval α)) := by
  let s := (Z.root.spans Z.shape).shift 1 ν
  have he (y : Lattice n) : ν (Z.root.matrices.eval y) = s (restrict L y) := by
    simpa [s] using ((Z.root.spans Z.shape).shift_eval 1 ν ⟨y, by rw [h]; trivial⟩).symm
  have hsum : α = ∑ i, α i • ClassicalTits.axis i := by
    ext i
    simp [Finset.sum_apply, ClassicalTits.axis, Pi.single_apply]
  have hs : s (restrict L α) = ∑ i, (α i : ℂ) * s (restrict L (ClassicalTits.axis i)) := by
    conv => lhs; rw [hsum]
    simp only [map_sum, map_zsmul]
    simp only [zsmul_eq_mul]
  rw [Parameter.rootValue, he, hs, Finset.mul_sum, Complex.exp_sum]
  apply Finset.prod_congr rfl
  intro i _
  rw [hr, he, ← Complex.exp_int_mul, mul_left_comm]

end Fine

section Comparison

variable {E : Type*} [RCLike E] {C' C'' M N : Levi κ n} {p q q' : Signed n}
  {F F₀ : Frame κ n E G} {a₀ : WeylLift P Q} {b₀ : WeylLift Q U} {w₀ : WeylLift P U}
  {V : ParabolicPair R} {B : ParabolicPair Q.zeroLevi}
  {a : WeylLift (P.refinement A) (Q.refinement B)} {b : WeylLift (Q.refinement B) V}
  {w : WeylLift (P.refinement A) V}
  (Z : PinnedPath L M N p q F a b w) (H : Paths L M N p q)
  (Z₀ : PinnedPath C C' C'' p q' F₀ a₀ b₀ w₀) (J : Paths C C' C'' p q')
  (h : L.splitCenter = ⊤) (x : A.ComplexDual)
  (φ : ClassicalAdjoint.Parameter L .split (1 : ComplexWeil →ₜ* ℂˣ))
  (hr : Z.ComplexRadial φ (P.parabolicRefinementParameter A x 0))
  {δ : Module.Dual ℝ P.splitPart}
  (hc : (labeling P).crossings (baseLabel P) (atLift a₀ Z₀.ha) = {δ})

local notation "D" => Z₀.grading J complexDegree

include h hr hc in
theorem complexCoordinates_of_radial (W : Weight n → WallBlock)
    {α : Lattice n} (ha : α ∈ crossedLines κ p) :
    Z.ComplexCoordinates φ x (RelativeGrading.spectrum (D) W |>.axis δ)
      (fun β => (D).degree (restrict C β)) α := by
  have hf := ((D).crossedLines_fibre J Z₀.hL Z₀.hp hc (Finset.mem_filter.mp ha).1).mp ha
  obtain ⟨hs, hd⟩ := Finset.mem_filter.mp hf
  obtain ⟨Y, he⟩ := Z₀.projected_coroot J complexDegree W Z.root.matrices
    (α := α) (by rw [h]; trivial) hs
  rw [hd] at he
  refine ⟨Y, he, fun t => ?_⟩
  rw [Z.complexRadial_eval φ _ h hr, he, P.parabolicRefinementParameter_apply]
  change Complex.exp ((t : ℂ) * (x Y + 0)) = _
  rw [add_zero]

variable (ht : Twist.split.Fits L) (htC : Twist.split.Fits C)
  (ψ : ClassicalAdjoint.Parameter C .split (1 : ComplexWeil →ₜ* ℂˣ))
  (hφ : φ.Bounded) (hψ : ψ.Bounded) (u : ℂˣ) (m : ℝ≥0) (hm : 0 < m)

local notation "𝒲" => complexBlocks H.P Z.hL (le_of_eq H.weights.first) ht φ.angularComplex
  (φ.angularComplex_bounded hφ) u m hm
local notation "Ξ" => RelativeGrading.spectrum (Z.grading H complexDegree) 𝒲
local notation "𝒟" => RelativeGrading.spectrum (D)
  (complexBlocks J.P Z₀.hL (le_of_eq J.weights.first) htC ψ hψ u m hm)

include h hr hc in
set_option maxHeartbeats 1000000 in
/-- The vector and blocks are both taken from the coarse pinned spectrum. -/
theorem complex_matches_of_radial (hd : RootModel.EvenEntries L R)
    (ha : a.rep = a₀.rep)
    (hi : R.ad a₀.rep⁻¹ B.regularElement.val = A.regularElement.val)
    (hdiag : ψ.RefinesDiagonal φ) :
    (Ξ).standard.MatchesPositions a₀ x ((𝒟).axis δ) ((𝒟).standard.blocks δ) := by
  apply Z.complex_matches_of_diagonal H h ht φ hφ x _ J (D) Z₀.hL htC ψ hψ u m hm hd a₀ ha hi
    Z₀.hp hc hdiag
  intro α hα
  exact Z.complexCoordinates_of_radial Z₀ J h x φ hr hc _ hα

end Comparison
end PinnedPath
end Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassical
