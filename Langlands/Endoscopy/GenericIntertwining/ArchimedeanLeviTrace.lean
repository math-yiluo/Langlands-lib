import Langlands.Endoscopy.GenericIntertwining.ArchimedeanGradedTrace
import Langlands.LocalFactor.BrauerKernel.Trace

/-! # Traces of the adjoint action on coarse classical weights -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTits ClassicalWeight ClassicalPinned MatrixWeight OppositeRoot
open CentralBlocks LiftScalar ClassicalMatrix ClassicalAdjoint ArchimedeanFactors
open Langlands.LocalFactor.Archimedean Langlands.Weil.Archimedean FiniteRepresentation
open scoped _root_.Matrix Pointwise Classical NNReal

theorem LiftScalar.HasWeights.trace {Y T : Type*} [AddCommGroup T] [AddCommGroup Y] [Module ℂ Y]
    {m : Module.End ℂ Y} {τ : T →+ Additive ℂˣ} {s : Finset T} (h : HasWeights m τ s) :
    LinearMap.trace ℂ Y m = ∑ α ∈ s, ((τ α).toMul : ℂ) := by
  obtain ⟨f, b, _, hd⟩ := h
  rw [LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace, ← Finset.sum_coe_sort (s := s)]
  apply Fintype.sum_equiv f
  exact hd

variable {κ : Kind} {n : ℕ} {L : Levi κ n} {P : Path (Weight n)}

namespace ClassicalAdjoint

variable {W : Type} [Group W] [TopologicalSpace W] {η : W →ₜ* ℂˣ}
  (φ : Parameter L .split η)

/-- The torus coordinates on an upper triangular conjugate by a Levi element.
The conjugating matrix may depend on the Weil element. -/
def Parameter.TriangularAt (w : W) (d : Fin n → ℂˣ) : Prop :=
  ∃ h : GL (Fin (size κ n)) ℂ, h ∈ group κ n ∧
    Blocks (fun a => restrict L (weight κ n a)) false h.val ∧
    ∃ hu : (h⁻¹ * φ.toFun w * h).val.IsUpperTriangular, diagUnit hu = d

theorem Parameter.exists_triangularAt (w : W) : ∃ d, φ.TriangularAt w d := by
  obtain ⟨h, hh, hb, hu⟩ := φ.triangularizer w
  exact ⟨_, h, hh, hb, hu, rfl⟩

private def reversal (P : Path (Weight n)) : Path (Weight n) where
  P₁ := P.P₁
  P₂ := -P.P₁
  P₃ := P.P₁
  disj₁ := P.disj₁
  disj₂ := by rw [neg_neg]; exact P.disj₁.symm
  disj₃ := P.disj₁
  w₁ := AddMonoidHom.id _
  w₂ := AddMonoidHom.id _
  maps₁ _ h := by rw [neg_neg, Finset.union_comm]; exact h
  maps₂ _ h := by rw [neg_neg, Finset.union_comm] at h; exact h

theorem Parameter.trace_weight (hL : L.Standard) (ht : Twist.split.Fits L)
    (hη : η ^ 2 = 1) (h₁ : P.P₁ ⊆ positiveWeights L) {β : Weight n} (hβ : β ∈ P.P₁)
    {w : W} {d : Fin n → ℂˣ} (hd : φ.TriangularAt w d) :
    traceFunction (constituent hη ht φ β).toFiniteRepresentation w =
      ∑ α ∈ lines L β, ((torusOf d α).toMul : ℂ) := by
  obtain ⟨h, hh, hb, hu, rfl⟩ := hd
  let M := adjointModel hL ht hη φ (reversal P) h₁ w hh hb hu
  have hr : β ∈ (reversal P).returning := by
    exact Finset.mem_filter.mpr ⟨Finset.mem_union_left _ hβ, hβ, by
      change -β ∈ -P.P₁
      simpa using hβ, hβ⟩
  have hp : ((M.diagram.pin β).representation w) = 1 := by
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    apply (adjointPair_adjoint hη ht φ).injective
    change adjointRead hη ht φ ((adjointDiagram hη ht φ).ρ w x.val) = adjointRead hη ht φ x.val
    rw [adjointDiagram_apply]
    simp [twistLie]
  obtain ⟨j, m, he, hm⟩ := M.levi β hr ((adjointPair_adjoint hη ht φ).stable β)
  have hj : j.conj 1 = 1 := by ext x; simp [LinearEquiv.conj_apply]
  rw [hp, hj, mul_one] at he
  exact (congrArg (LinearMap.trace ℂ _) he).trans hm.trace

end ClassicalAdjoint

namespace ArchimedeanClassical.RelativeGrading

open Langlands.RealReductive SmoothModel SmoothModel.WeylLift SmoothModel.WeylLift.CompactLabel

private theorem model_trace (xs : List ComplexCharacterData) (w : ComplexWeil) :
    (xs.map fun χ => (χ.character w : ℂ)).sum = traceFunction (complexModel xs).val w := by
  induction xs with
  | nil =>
    change 0 = LinearMap.trace ℂ (Fin 0 → ℂ) LinearMap.id
    rw [LinearMap.trace_id, Module.finrank_fin_fun, Nat.cast_zero]
  | cons χ xs ih =>
    rw [List.map_cons, List.sum_cons, ih]
    have hl : traceFunction χ.representation.val w = (χ.character w : ℂ) := by
      change LinearMap.trace ℂ ℂ ((χ.character w : ℂ) • LinearMap.id) = _
      rw [map_smul, LinearMap.trace_id, Module.finrank_self]
      simp
    rw [← hl]
    exact (LinearMap.trace_prodMap' (χ.representation.val.representation w)
      ((complexModel xs).val.representation w)).symm

variable (hL : L.Standard) (h₁ : P.P₁ ⊆ positiveWeights L) (ht : Twist.split.Fits L)
  (φ : ClassicalAdjoint.Parameter L .split (1 : ComplexWeil →ₜ* ℂˣ)) (hφ : φ.Bounded)

theorem complex_trace_weight {β : Weight n} (hβ : β ∈ P.P₁)
    {w : ComplexWeil} {d : Fin n → ℂˣ} (hd : φ.TriangularAt w d) :
    ((complexModelAt hL h₁ ht φ hφ β).blocks.map fun χ => (χ.character w : ℂ)).sum =
      ∑ α ∈ lines L β, ((torusOf d α).toMul : ℂ) := by
  let J := φ.toClassical hL ht (one_pow 2) P h₁ (-1 : ComplexWeil)
  let H := φ.toClassical_compact (one_pow 2) ht hL hφ P h₁ (-1 : ComplexWeil)
  let B := J.complexPresentationsOfCompact H β
  change (B.blocks.map fun χ => (χ.character w : ℂ)).sum = _
  rw [model_trace, traceFunction_eq_of_equiv B.intertwiner]
  exact φ.trace_weight hL ht (by ext w'; simp) h₁ hβ hd

variable {𝔸 G : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G} {S : ParabolicPair R}
  {j k : CompactLabel S} (D : RelativeGrading j k P)

/-- Graded sum over the absolute coroots in the fibre of one direction. -/
def diagonalTrace (L : Levi κ n) (δ : Module.Dual ℝ S.splitPart) (t : ℝ) (d : Fin n → ℂˣ) : ℂ :=
  ∑ β ∈ D.weights.fibre δ, (t : ℂ) ^ (D.degree β).val *
    ∑ α ∈ lines L β, ((torusOf d α).toMul : ℂ)

/-- Graded list before passing to the standard blocks of the complex spectrum. -/
def complexList (δ : Module.Dual ℝ S.splitPart) :=
  (D.weights.fibre δ).toList.map (fun β => (D.degree β, complexModelAt hL h₁ ht φ hφ β))

theorem complex_trace {δ : Module.Dual ℝ S.splitPart}
    (hδ : δ ∈ (labeling S).pos (baseLabel S)) (t : ℝ)
    {w : ComplexWeil} {d : Fin n → ℂˣ} (hd : φ.TriangularAt w d) :
    Wall.Position.complexTrace (D.complexList hL h₁ ht φ hφ δ) t w = D.diagonalTrace L δ t d := by
  simp only [complexList, Wall.Position.complexTrace, List.map_map, Function.comp_def,
    Finset.sum_map_toList, diagonalTrace]
  apply Finset.sum_congr rfl
  intro β hβ
  obtain ⟨hs, he⟩ := Finset.mem_filter.mp hβ
  have hp := (D.weights.start β hs).mpr (he.symm ▸ hδ)
  rw [complex_trace_weight hL h₁ ht φ hφ hp hd]

theorem complex_expansion {δ : Module.Dual ℝ S.splitPart}
    (hδ : δ ∈ (labeling S).pos (baseLabel S)) (u : ℂˣ) (m : ℝ≥0) (hm : 0 < m)
    {I : Type*} (ys : List I) (r : I → ℕ+) (v : I → ComplexWeil →* ℂ) (p : I → Wall.Position)
    (h : ∀ w, ∃ d, φ.TriangularAt w d ∧ ∀ t,
      D.diagonalTrace L δ t d = (ys.map fun i => (t : ℂ) ^ (r i).val * v i w).sum)
    (hp : ∀ i ∈ ys, (p i).ReadsComplex (r i) (v i)) :
    Wall.Position.Expansion 1 0
      ((D.spectrum (complexBlocks P hL h₁ ht φ hφ u m hm)).standard.blocks δ) (ys.map p) := by
  change Wall.Position.Expansion 1 0
    (((D.spectrum (complexBlocks P hL h₁ ht φ hφ u m hm)).blocks δ).standard) _
  rw [spectrum, Path.Rays.graded_blocks _ _ _ hδ]
  have he : ∀ t w, Wall.Position.complexTrace (D.complexList hL h₁ ht φ hφ δ) t w =
      (ys.map fun i => (t : ℂ) ^ (r i).val * v i w).sum := by
    intro t w
    obtain ⟨d, hd, ht'⟩ := h w
    exact (D.complex_trace hL h₁ ht φ hφ hδ t hd).trans (ht' t)
  have h' := Wall.Position.expansion_of_complexTrace (D.complexList hL h₁ ht φ hφ δ) ys r v p he hp
  simpa only [complexList, Path.Rays.spectrum, WallSpectrum.standard, WallSpectrum.complex, List.map_map,
    Function.comp_def, complexBlocks, complexModelAt, WallBlock.standard] using h'

end ArchimedeanClassical.RelativeGrading
end Langlands.Endoscopy.GenericIntertwining
