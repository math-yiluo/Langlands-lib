import Langlands.Representation.RealReductive.HarishChandraIntegratedIntertwiner
import Langlands.Representation.RealReductive.HarishChandraSpaceDense
import Langlands.TraceFormula.IsotypicTrace.OccurrenceTrace

/-! # The trace of a projected integrated action -/

noncomputable section

open MeasureTheory Langlands.Analysis.OperatorIdeals Langlands.TraceFormula.IsotypicTrace

set_option autoImplicit false

namespace Langlands.RealReductive

private theorem operatorTrace_eq_trace_of_dense_range
    {E V : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    [AddCommGroup V] [Module ℂ V]
    (D : E →L[ℂ] E) (H : Submodule ℂ E) (hH : Dense (H : Set E))
    (J : V →ₗ[ℂ] E) (hJ : Function.Injective J) (W : Submodule ℂ V) [FiniteDimensional ℂ W]
    (L : Module.End ℂ W) (hD : ∀ x : H, D x.val ∈ W.map J)
    (hact : ∀ y : W, D (J y) = J (L y)) :
    operatorTrace D = LinearMap.trace ℂ W L := by
  let M := W.map J
  let : FiniteDimensional ℂ M := Module.Finite.map _ _
  let : CompleteSpace M := FiniteDimensional.complete ℂ M
  have hrange (x : E) : D x ∈ M :=
    closure_minimal (fun y hy => hD ⟨y, hy⟩)
      (M.closed_of_finiteDimensional.preimage D.continuous) (hH x)
  let C := D.codRestrict M hrange
  have hclass : IsTraceClass D := (operatorTrace_finite_compression M.subtypeL C).1
  exact operatorTrace_eq_trace_of_range D hclass J hJ W L hrange hact

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G} (π τ : HilbertRepresentation.{v, w} G)
  [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
  (μ : Measure R.zeroGroup) [IsFiniteMeasureOnCompacts μ] {χ : R.splitComponent →* ℂˣ}

local notation "Hπ" => harishChandraSpace R π.toFrechet
local notation "Hτ" => harishChandraSpace R τ.toFrechet

variable (f q : TestFunction R χ)
  (hπ : IsAdmissibleLC π.action R.maximalCompact)
  (hτ : IsAdmissibleLC τ.action R.maximalCompact)

/-- A bounded operator with image in the Harish-Chandra space restricts to an
endomorphism of that space. -/
def harishChandraOperator (B : π.Space →L[ℂ] π.Space) (hB : B.toLinearMap.range ≤ Hπ) :
    Module.End ℂ Hπ :=
  (B.toLinearMap.comp (Hπ).subtype).codRestrict Hπ (fun x => hB ⟨x.val, rfl⟩)

include hπ hτ in
set_option backward.isDefEq.respectTransparency false in
/-- The integrated action of `q` has the trace of the integrated action of `f` in `π`
when its action on the Harish-Chandra space of `τ` is projection of the `f` action
onto an embedded copy of the Harish-Chandra module of `π`. -/
theorem operatorTrace_integratedOperator_of_projector
    (hS : (integratedOperator π μ f).toLinearMap.range ≤ Hπ)
    (hT : (integratedOperator τ μ f).toLinearMap.range ≤ Hτ)
    (hfin : FiniteDimensional ℂ (integratedOperator π μ f).toLinearMap.range)
    (A : Hπ →ₗ[ℂ] Hτ) (hA : Function.Injective A)
    (hAK : ∀ k x, A (harishChandraKAction R π.toFrechet k x) =
      harishChandraKAction R τ.toFrechet k (A x))
    (hAL : ∀ X x, A (harishChandraLieAction R π.toFrechet X x) =
      harishChandraLieAction R τ.toFrechet X (A x))
    (P : Module.End ℂ Hτ) (hP : IsIdempotentElem P) (hAP : A.range = P.range)
    (hPK : ∀ k x, P (harishChandraKAction R τ.toFrechet k x) =
      harishChandraKAction R τ.toFrechet k (P x))
    (hPL : ∀ X x, P (harishChandraLieAction R τ.toFrechet X x) =
      harishChandraLieAction R τ.toFrechet X (P x))
    (hq : ∀ x y : Hτ, integratedOperator τ μ f x.val = y.val →
      integratedOperator τ μ q x.val = (P y).val) :
    operatorTrace (integratedOperator τ μ q) = operatorTrace (integratedOperator π μ f) := by
  let S := harishChandraOperator π (integratedOperator π μ f) hS
  let T := harishChandraOperator τ (integratedOperator τ μ f) hT
  have hq' (x : Hτ) : integratedOperator τ μ q x.val = (P (T x)).val :=
    hq x (T x) rfl
  have hAint (x : Hπ) : T (A x) = A (S x) :=
    integratedOperator_intertwines_harishChandra π μ τ hπ hτ
      (isHarishChandraModuleOf_harishChandra R π.toFrechet)
      (isHarishChandraModuleOf_harishChandra R τ.toFrechet) A hAK hAL f x (S x) (T (A x))
      rfl rfl
  have hPint (x : Hτ) : T (P x) = P (T x) :=
    integratedOperator_intertwines_harishChandra τ μ τ hτ hτ
      (isHarishChandraModuleOf_harishChandra R τ.toFrechet)
      (isHarishChandraModuleOf_harishChandra R τ.toFrechet) P hPK hPL f x (T x) (T (P x))
      rfl rfl
  have hPfix (x : Hπ) : P (A x) = A x := by
    obtain ⟨y, hy⟩ : A x ∈ P.range := hAP ▸ ⟨x, rfl⟩
    rw [← hy, ← Module.End.mul_apply, hP.eq]
  let W := S.range
  let L : Module.End ℂ W := (S.comp W.subtype).codRestrict W (fun x => ⟨x.val, rfl⟩)
  let J := (Hτ).subtype.comp A
  let Srange := (integratedOperator π μ f).toLinearMap.range
  let e : W →ₗ[ℂ] Srange := ((Hπ).subtype.comp W.subtype).codRestrict Srange (by
    rintro ⟨x, y, rfl⟩
    exact ⟨y.val, rfl⟩)
  let : FiniteDimensional ℂ W := FiniteDimensional.of_injective e (by
    intro x y he
    exact Subtype.ext (Subtype.ext (congrArg (fun z : Srange => z.val) he)))
  have htrS := operatorTrace_eq_trace_of_dense_range (integratedOperator π μ f)
    Hπ (dense_harishChandraSpace R π.toFrechet) (Hπ).subtype Subtype.val_injective W L
    (fun x => ⟨S x, ⟨x, rfl⟩, rfl⟩) (fun _ => rfl)
  have htrQ := operatorTrace_eq_trace_of_dense_range (integratedOperator τ μ q)
    Hτ (dense_harishChandraSpace R τ.toFrechet) J (Subtype.val_injective.comp hA) W L
    (by
      intro x
      obtain ⟨y, hy⟩ : P x ∈ A.range := hAP.symm ▸ ⟨x, rfl⟩
      refine ⟨S y, ⟨y, rfl⟩, ?_⟩
      change (A (S y)).val = integratedOperator τ μ q x.val
      rw [← hAint, hy, hPint, hq'])
    (by
      intro y
      change integratedOperator τ μ q (A y.val).val = (A (S y.val)).val
      rw [hq']
      rw [hAint, hPfix])
  exact htrQ.trans htrS.symm

end Langlands.RealReductive
