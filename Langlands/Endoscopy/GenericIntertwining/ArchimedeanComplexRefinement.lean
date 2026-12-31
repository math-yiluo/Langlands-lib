import Langlands.Endoscopy.GenericIntertwining.ArchimedeanCrossedLines

/-! # Matching the complex wall after a split refinement -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.GenericIntertwining

open Langlands.RealReductive Langlands.Weil.Archimedean ArchimedeanFactors
open ClassicalTits ClassicalWeight ClassicalAdjoint LiftScalar
open SmoothModel SmoothModel.Wall SmoothModel.WeylLift SmoothModel.WeylLift.CompactLabel
open scoped _root_.Matrix Classical NNReal

variable {n : ℕ} {κ : Kind} {L C : Levi κ n}

namespace ClassicalAdjoint.Parameter

variable {W : Type} [Group W] [TopologicalSpace W] {η : W →ₜ* ℂˣ}
  (ψ : Parameter C .split η) (φ : Parameter L .split η)

/-- Pointwise triangularization in the coarse Levi with diagonal entries
read from the fine parameter's coordinate blocks. -/
def RefinesDiagonal : Prop :=
  ∀ w, ∃ d, ψ.TriangularAt w d ∧ ∀ i, (d i : ℂ) = (φ.blockMatrix i w).det

theorem RefinesDiagonal.values (h : ψ.RefinesDiagonal φ) (w : W) :
    ∃ d, ψ.TriangularAt w d ∧ ∀ α, ((torusOf d α).toMul : ℂ) = φ.rootValue α w := by
  obtain ⟨d, hd, hi⟩ := h w
  refine ⟨d, hd, fun α => ?_⟩
  simp only [torusOf_toMul, hi, rootValue]

/-- The multiplicative function on the Weil group read from a lattice element. -/
def rootCharacter (ht : Twist.split.Fits L) (h : L.splitCenter = ⊤) (α : Lattice n) :
    W →* ℂ where
  toFun := φ.rootValue α
  map_one' := φ.rootValue_one α
  map_mul' := φ.rootValue_mul ht h α

end ClassicalAdjoint.Parameter

namespace ArchimedeanClassical.PinnedPath

open RelativeGrading

variable {K E : Type*} [RCLike K] [RCLike E]
  [IsModuleTopology ℝ (Matrix (Coord κ n) (Coord κ n) K)]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup (Matrix (Coord κ n) (Coord κ n) K) G}
  {P Q V : ParabolicPair R} {A : ParabolicPair P.zeroLevi} {B : ParabolicPair Q.zeroLevi}
  {M N : Levi κ n} {p q : Signed n} {F : Frame κ n E G}
  {a : WeylLift (P.refinement A) (Q.refinement B)} {b : WeylLift (Q.refinement B) V}
  {w : WeylLift (P.refinement A) V}
  (Z : PinnedPath L M N p q F a b w) (H : Paths L M N p q)
  (h : L.splitCenter = ⊤) (ht : Twist.split.Fits L)
  (φ : ClassicalAdjoint.Parameter L .split (1 : ComplexWeil →ₜ* ℂˣ)) (hφ : φ.Bounded)
  (x : A.ComplexDual) (H₀ : P.splitPart)

local notation "h₁" => le_of_eq H.weights.first

/-- The outer component of the coroot is fixed by the degree. Its inner
component tests the radial parameter of the corresponding absolute line. -/
def ComplexCoordinates (r : Lattice n → ℕ+) (α : Lattice n) : Prop :=
  ∃ Y : A.splitPart, Z.root.matrices.eval α =
      P.refinementSplitEquiv A (Y, ((2 : ℝ) * (r α).val) • H₀) ∧
    ∀ t : ℝ, φ.rootValue α (radialUnit t) = Complex.exp ((t : ℂ) * x Y)

include hφ in
private theorem position_of_coordinates {r : Lattice n → ℕ+} {α : Lattice n}
    (ha : α ∈ positive κ n) (hb : restrict L α ∈ H.P.P₁)
    (hc : Z.ComplexCoordinates φ x H₀ r α) :
    ∃ f : Position, f.OnCoroot x H₀ complexDegree (Z.root.matrices.eval α) ∧
      f.ReadsComplex (r α) (φ.rootCharacter ht h α) := by
  obtain ⟨Y, hy, hv⟩ := hc
  obtain ⟨χ, _, he⟩ := complex_single Z.hL h₁ hb ht φ hφ h
  let f : Position := ⟨.inr χ.weight.natAbs, (r α).val, x Y / 2⟩
  have hx : x Y = 2 * f.offset := by change x Y = 2 * (x Y / 2); ring
  refine ⟨f, ⟨(r α).val, Y, by positivity, ?_, ?_, hy⟩, rfl, ?_, χ.weight, rfl, ?_⟩
  · simp [f]
  · simpa [complexDegree] using hx
  · intro t
    exact (hv t).trans (by rw [hx])
  · intro z hz
    change φ.rootValue α z = _
    rw [← complex_character Z.hL h₁ ht h ha hb φ hφ he]
    simp [χ.character_eq, hz]

variable {C' C'' : Levi κ n} {q' : Signed n} {j k : CompactLabel P}
  (J : Paths C C' C'' p q') (D : RelativeGrading j k J.P)
  (hC : C.Standard) (htC : Twist.split.Fits C)
  (ψ : ClassicalAdjoint.Parameter C .split (1 : ComplexWeil →ₜ* ℂˣ)) (hψ : ψ.Bounded)
  (u : ℂˣ) (m : ℝ≥0) (hm : 0 < m)

local notation "𝒲" => complexBlocks H.P Z.hL h₁ ht φ.angularComplex
  (φ.angularComplex_bounded hφ) u m hm
local notation "Ξ" => RelativeGrading.spectrum (Z.grading H complexDegree) 𝒲
local notation "𝒟" => D.spectrum (complexBlocks J.P hC (le_of_eq J.weights.first) htC ψ hψ u m hm)

include h in
set_option maxHeartbeats 1600000 in
/-- The coarse grading and the fine pinned path use the same signed Weyl
step. The fine spectrum uses only the angular part of its parameter. -/
theorem complex_matches_of_diagonal (hd : RootModel.EvenEntries L R)
    (w₀ : WeylLift P Q) (hr : a.rep = w₀.rep)
    (hi : R.ad w₀.rep⁻¹ (B.regularElement : Matrix (Coord κ n) (Coord κ n) K) =
      (A.regularElement : Matrix (Coord κ n) (Coord κ n) K))
    (hp : C.Relative C' p) {δ : Module.Dual ℝ P.splitPart}
    (hc : (labeling P).crossings (baseLabel P) j = {δ})
    (hdiag : ψ.RefinesDiagonal φ)
    (hcoord : ∀ α ∈ crossedLines κ p, Z.ComplexCoordinates φ x H₀
      (fun α => D.degree (restrict C α)) α) :
    (Ξ).standard.MatchesPositions w₀ x H₀ ((𝒟).standard.blocks δ) := by
  let Γ := w₀.refinedDirections A
  have hΓ : Γ = (labeling (P.refinement A)).crossings
      (baseLabel (P.refinement A)) (atLift a Z.ha) := refinedDirections_eq hr hi Z.ha
  obtain ⟨ι, hι⟩ := Z.exists_lineIndex H complexDegree hd (Γ := Γ)
    (fun _ hγ => WeylLift.refined_positive hγ)
  let r := fun α => D.degree (restrict C α)
  have ho : ∀ γ ∈ Γ, ι γ ∈ crossedLines κ p := by
    intro γ hγ
    obtain ⟨ha, hb, he⟩ := hι γ hγ
    rw [(Z.grading H complexDegree).mem_crossedLines H Z.hL Z.hp ha, he, ← hΓ]
    exact ⟨hb, hγ⟩
  have hf : ∀ γ ∈ Γ, ∃ f : Position,
      f.OnCoroot x H₀ complexDegree (Z.root.matrices.eval (ι γ)) ∧
      f.ReadsComplex (r (ι γ)) (φ.rootCharacter ht h (ι γ)) := by
    intro γ hγ
    exact Z.position_of_coordinates H h ht φ hφ x H₀ (hι γ hγ).1 (hι γ hγ).2.1
      (hcoord _ (ho γ hγ))
  let _ : Nonempty Position := ⟨⟨.inr 0, 0, 0⟩⟩
  choose! f haxis hread using hf
  refine Z.complex_matches H h ht hd w₀ x H₀ _ f φ hφ u m hm ?_ ?_
  · intro γ hγ α _ hb he
    have hu := Z.lineIndex_unique H complexDegree h hι hγ hb he
    subst α
    exact ⟨haxis γ hγ, (hread γ hγ).2.2⟩
  · have hδ := ((labeling P).mem_crossings (baseLabel P) j).mp
      (show δ ∈ (labeling P).crossings (baseLabel P) j by rw [hc]; exact Finset.mem_singleton_self _)
    refine D.complex_expansion hC (le_of_eq J.weights.first) htC ψ hψ hδ.1 u m hm Γ.toList
      (fun γ => r (ι γ)) (fun γ => φ.rootCharacter ht h (ι γ)) f ?_
      (fun γ hγ => hread γ (Finset.mem_toList.mp hγ))
    intro z
    obtain ⟨d, hd', hv⟩ := ClassicalAdjoint.Parameter.RefinesDiagonal.values ψ φ hdiag z
    refine ⟨d, hd', fun t => ?_⟩
    rw [D.diagonalTrace_crossed J hC hp hc, Z.sum_crossedLines H complexDegree h hι hΓ,
      Finset.sum_map_toList]
    apply Finset.sum_congr rfl
    intro γ _
    rw [hv]
    rfl

end ArchimedeanClassical.PinnedPath
end Langlands.Endoscopy.GenericIntertwining
