import Langlands.Endoscopy.GenericIntertwining.ArchimedeanSplitQuadratic
import Langlands.Representation.RealReductive.ParabolicNilradicalDual
import Langlands.Representation.RealReductive.ParabolicDiscriminant
import Langlands.Representation.RealReductive.ParabolicEvaluation
import Langlands.Representation.RealReductive.ParabolicLeviTrace
import Langlands.Representation.RealReductive.ZeroLeviLieAlgebraProof

/-! # Ordering the trace Casimir along a parabolic -/

noncomputable section
set_option autoImplicit false

namespace Langlands.RealReductive.ParabolicPair

open private regularTrace_dagger from Langlands.Representation.RealReductive.ParabolicLeviTrace
open private nilTraceDual from Langlands.Representation.RealReductive.ParabolicNilradicalDual

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  (P : ParabolicPair R)

local notation "B" => R.lieAlgebraTraceForm
local notation "𝔤" => R.lieAlgebra
local notation "hz₀" => Langlands.RealReductive.zeroLeviLieAlgebra
local notation "ιₘ" => P.zeroLeviLieMap hz₀
local notation "ιₐ" => P.splitLieMap
local notation "ι₊" => P.nilTraceMap
local notation "ι₋" => P.oppTraceMap
local notation "Xₘ" => P.zeroLevi.regularTraceBasis
local notation "Yₘ" => P.zeroLevi.regularTraceDual
local notation "Xₐ" => P.splitCasimirBasis
local notation "Yₐ" => P.splitCasimirDual
local notation "X₊" => P.nilCasimirVector
local notation "X₋" => P.oppCasimirVector

private theorem trace_zero_of_involution_zero (X Y : 𝔤)
    (h : involutionTraceForm R.dagger X (R.dagger Y) = 0) : B X Y = 0 := by
  rw [R.lieAlgebraTraceForm_comm, R.lieAlgebraTraceForm_apply]
  rw [involutionTraceForm_apply, R.dagger.apply_apply, ← R.dagger.apply_mul,
    regularTrace_dagger] at h
  linarith

private theorem trace_nil_nil (X Y : P.nilradical) : B (ι₊ X) (ι₊ Y) = 0 :=
  trace_zero_of_involution_zero _ _ (P.involutionTraceForm_nilradical_dagger X.prop Y.prop)

private theorem trace_opp_opp (X Y : P.nilradical) : B (ι₋ X) (ι₋ Y) = 0 := by
  apply trace_zero_of_involution_zero
  change involutionTraceForm R.dagger (R.dagger X) (R.dagger (R.dagger Y)) = 0
  rw [R.dagger.apply_apply, involutionTraceForm_comm]
  exact P.involutionTraceForm_nilradical_dagger Y.prop X.prop

private theorem trace_nil_levi (X : P.nilradical) (Z : 𝔤) (hZ : (Z : 𝔸) ∈ P.leviLie) :
    B (ι₊ X) Z = 0 :=
  trace_zero_of_involution_zero _ _
    (P.involutionTraceForm_nilradical_leviLie X.prop (P.dagger_mem_leviLie hZ))

private theorem trace_opp_levi (X : P.nilradical) (Z : 𝔤) (hZ : (Z : 𝔸) ∈ P.leviLie) :
    B (ι₋ X) Z = 0 := by
  apply trace_zero_of_involution_zero
  change involutionTraceForm R.dagger (R.dagger X) (R.dagger Z) = 0
  rw [involutionTraceForm_dagger R, R.dagger.apply_apply]
  exact P.involutionTraceForm_nilradical_leviLie X.prop hZ

private theorem trace_zero_split (X : P.zeroLevi.lieAlgebra) (H : P.splitPart) :
    B (ιₘ X) (ιₐ H) = 0 := by
  rw [R.lieAlgebraTraceForm_apply]
  exact (((hz₀ 𝔸 G R P X).mp X.prop).choose_spec H H.prop).2

private theorem trace_zero_zero (X Y : P.zeroLevi.lieAlgebra) :
    B (ιₘ X) (ιₘ Y) = P.zeroLevi.lieAlgebraTraceForm X Y := by
  rw [R.lieAlgebraTraceForm_apply, P.zeroLevi.lieAlgebraTraceForm_apply]
  rfl

private theorem trace_split_split (X Y : P.splitPart) :
    B (ιₐ X) (ιₐ Y) = P.splitTraceForm Y X := by
  rw [R.lieAlgebraTraceForm_comm, R.lieAlgebraTraceForm_apply, splitTraceForm_apply]
  rfl

private def traceResolution (Z : 𝔤) : 𝔤 :=
  (∑ i, B (ιₘ (Xₘ i)) Z • ιₘ (Yₘ i)) + (∑ i, B (ιₐ (Xₐ i)) Z • ιₐ (Yₐ i)) +
    ((∑ i, B (X₊ i) Z • X₋ i) + ∑ i, B (X₋ i) Z • X₊ i)

private theorem traceResolution_add (Z W : 𝔤) :
    P.traceResolution (Z + W) = P.traceResolution Z + P.traceResolution W := by
  simp only [traceResolution, map_add, add_smul, Finset.sum_add_distrib]
  abel

private theorem traceResolution_levi (Z : 𝔤) (hZ : (Z : 𝔸) ∈ P.leviLie) :
    P.traceResolution Z =
      (∑ i, B (ιₘ (Xₘ i)) Z • ιₘ (Yₘ i)) + ∑ i, B (ιₐ (Xₐ i)) Z • ιₐ (Yₐ i) := by
  simp only [traceResolution, nilCasimirVector, oppCasimirVector, P.trace_nil_levi _ Z hZ,
    P.trace_opp_levi _ Z hZ, zero_smul, Finset.sum_const_zero, add_zero]

private theorem traceResolution_zeroLevi (Z : P.zeroLevi.lieAlgebra) :
    P.traceResolution (ιₘ Z) = ιₘ Z := by
  rw [P.traceResolution_levi (ιₘ Z) (P.zeroLeviToLevi hz₀ Z).prop]
  have h (H : P.splitPart) : B (ιₐ H) (ιₘ Z) = 0 :=
    (R.lieAlgebraTraceForm_comm _ _).trans (P.trace_zero_split Z H)
  simp only [h, zero_smul, Finset.sum_const_zero, add_zero, trace_zero_zero]
  simpa only [map_sum, map_smul] using congrArg (ιₘ) (P.zeroLevi.sum_regularTraceDual Z)

private theorem traceResolution_split (Z : P.splitPart) :
    P.traceResolution (ιₐ Z) = ιₐ Z := by
  rw [P.traceResolution_levi _ (P.splitPart_le_leviLie Z.prop)]
  simp only [trace_zero_split, zero_smul, Finset.sum_const_zero, zero_add, trace_split_split]
  simpa only [map_sum, map_smul] using congrArg (ιₐ) (P.sum_splitCasimirDual Z)

private theorem traceResolution_nil (Z : P.nilradical) :
    P.traceResolution (ι₊ Z) = ι₊ Z := by
  have hm (X : P.zeroLevi.lieAlgebra) : B (ιₘ X) (ι₊ Z) = 0 :=
    (R.lieAlgebraTraceForm_comm _ _).trans (P.trace_nil_levi Z _ (P.zeroLeviToLevi hz₀ X).prop)
  have ha (H : P.splitPart) : B (ιₐ H) (ι₊ Z) = 0 :=
    (R.lieAlgebraTraceForm_comm _ _).trans (P.trace_nil_levi Z _ (P.splitPart_le_leviLie H.prop))
  simp only [traceResolution, hm, ha, nilCasimirVector, trace_nil_nil, zero_smul,
    Finset.sum_const_zero, zero_add]
  exact P.sum_nilCasimirVector Z

private theorem traceResolution_opp (Z : P.nilradical) :
    P.traceResolution (ι₋ Z) = ι₋ Z := by
  have hm (X : P.zeroLevi.lieAlgebra) : B (ιₘ X) (ι₋ Z) = 0 :=
    (R.lieAlgebraTraceForm_comm _ _).trans (P.trace_opp_levi Z _ (P.zeroLeviToLevi hz₀ X).prop)
  have ha (H : P.splitPart) : B (ιₐ H) (ι₋ Z) = 0 :=
    (R.lieAlgebraTraceForm_comm _ _).trans (P.trace_opp_levi Z _ (P.splitPart_le_leviLie H.prop))
  simp only [traceResolution, hm, ha, oppCasimirVector, trace_opp_opp, zero_smul,
    Finset.sum_const_zero, zero_add, add_zero]
  exact P.sum_oppCasimirVector Z

private theorem traceResolution_eq (Z : 𝔤) : P.traceResolution Z = Z := by
  obtain ⟨⟨n, L, t⟩, h⟩ := P.leviNilradicalDecomposition.surjective Z
  let l : P.leviLieSubalgebra := ⟨L, P.mem_leviGroup_lieAlgebra.mp L.prop⟩
  change ι₊ n + (P.leviInclusion l + ι₋ t) = Z at h
  have hl : P.leviInclusion l = ιₐ (P.leviSplitProjection l) +
      ιₘ (P.leviZeroProjection hz₀ l) := P.leviInclusion_eq_split_add_zero hz₀ l
  rw [← h, hl]
  simp only [traceResolution_add, traceResolution_zeroLevi, traceResolution_split,
    traceResolution_nil, traceResolution_opp]

theorem nilCasimirBracket_eq_sum :
    P.nilCasimirBracket = ∑ i, (2 * P.rho (Xₐ i)) • ιₐ (Yₐ i) := by
  have hm (Z : P.zeroLevi.lieAlgebra) : B (ιₘ Z) P.nilCasimirBracket = 0 := by
    rw [R.lieAlgebraTraceForm_comm]
    exact (P.nilCasimirBracket_pair (P.zeroLeviToLevi hz₀ Z)).trans (by
      rw [P.leviSplitProjection_zeroLevi, map_zero, mul_zero])
  have ha (H : P.splitPart) : B (ιₐ H) P.nilCasimirBracket = 2 * P.rho H := by
    have h : P.leviSplitProjection (P.splitLeviInclusion H) = H :=
      Subtype.ext (P.splitProj_of_mem H.prop)
    rw [R.lieAlgebraTraceForm_comm]
    exact (P.nilCasimirBracket_pair (P.splitLeviInclusion H)).trans (by rw [h])
  conv => lhs; rw [← P.traceResolution_eq P.nilCasimirBracket,
    P.traceResolution_levi _ P.nilCasimirBracket_mem_leviLie]
  simp only [hm, ha, zero_smul, Finset.sum_const_zero, zero_add]

variable {A : Type*} [Ring A] [Algebra ℝ A] (D : R.lieAlgebra →ₗ[ℝ] A)

/-- Split quadratic term including the linear correction from placing the
positive nilradical on the left. -/
def orderedSplitCasimir : A :=
  ∑ i, (D (ιₐ (Xₐ i)) * D (ιₐ (Yₐ i)) - (2 * P.rho (Xₐ i)) • D (ιₐ (Yₐ i)))

private theorem traceCasimirOperator_blocks :
    R.traceCasimirOperator D =
      P.zeroLevi.traceCasimirOperator (D.comp (ιₘ).toLinearMap) +
      (∑ i, D (ιₐ (Xₐ i)) * D (ιₐ (Yₐ i))) +
      ((∑ i, D (X₊ i) * D (X₋ i)) + ∑ i, D (X₋ i) * D (X₊ i)) := by
  let x := Sum.elim (Sum.elim (fun i => ιₘ (Xₘ i)) (fun i => ιₐ (Xₐ i))) (Sum.elim X₊ X₋)
  let y := Sum.elim (Sum.elim (fun i => ιₘ (Yₘ i)) (fun i => ιₐ (Yₐ i))) (Sum.elim X₋ X₊)
  have h (Z : 𝔤) : ∑ k, B (x k) Z • y k = Z := by
    simp only [x, y, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
    exact P.traceResolution_eq Z
  unfold RealReductiveGroup.traceCasimirOperator
  rw [R.traceContraction_eq_sum _ x y h]
  simp only [x, y, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr]
  rfl

/-- Parabolic decomposition of the trace Casimir in any representation of
the Lie algebra in an associative real algebra. -/
theorem traceCasimirOperator_decomposition
    (hD : ∀ X Y, D ⁅X, Y⁆ = D X * D Y - D Y * D X) :
    R.traceCasimirOperator D =
      P.zeroLevi.traceCasimirOperator (D.comp (ιₘ).toLinearMap) +
      P.orderedSplitCasimir D +
      ∑ i, (D (X₊ i) * D (X₋ i) + D (X₊ i) * D (X₋ i)) := by
  have hb := congrArg D P.nilCasimirBracket_eq_sum
  simp only [nilCasimirBracket, map_sum, map_smul, hD, Finset.sum_sub_distrib] at hb
  rw [P.traceCasimirOperator_blocks D, orderedSplitCasimir, Finset.sum_sub_distrib,
    Finset.sum_add_distrib, ← hb]
  abel

end Langlands.RealReductive.ParabolicPair
