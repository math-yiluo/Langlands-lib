import Langlands.Representation.RealReductive.FiniteDimensionalTensorCharacter
import Langlands.Representation.RealReductive.FullSliceEnvelopingTrace
import Langlands.Representation.RealReductive.HarishChandraIntegratedIntertwiner
import Langlands.Representation.RealReductive.HarishChandraModuleEquivalence
import Langlands.Representation.RealReductive.HarishChandraSpaceDense
import Langlands.Representation.RealReductive.TensoringCharacterProjector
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

universe u v w i

section ProjectedTrace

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

end ProjectedTrace

namespace TensoringCharacterProjector

open Langlands.Archimedean UniversalEnvelopingAlgebra
open scoped Matrix

attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}
  {δ π F : HilbertRepresentation.{v, w} G} [FiniteDimensional ℂ F.Space]
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
  {μ : Measure R.zeroGroup} [μ.IsHaarMeasure] {χ : R.splitComponent →* ℂˣ}

variable {ρδ : Representation ℂ R.maximalCompact (harishChandraSpace R δ.toFrechet)}
  {dδ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace R δ.toFrechet)}
  {ζ : R.envelopingCenter →ₐ[ℂ] ℂ} {J : Type i} {ψ : J → R.envelopingCenter →ₐ[ℂ] ℂ}
  (p : TensoringCharacterProjector (R := R) (π := π) (F := F) ρδ dδ ζ ψ)

local notation "T" => F.tensorFiniteDimensional π
local notation "T₀" => HilbertRepresentation.toFrechet T

set_option backward.isDefEq.respectTransparency false in
/-- On full slices, a tensoring projector realizes the trace on its image by
enveloping differentiation of the test on the Hilbert tensor product. -/
theorem operatorTrace_fullSliceEnvelopingTest
    (hR : R.IsInnerType) (h₀ : R.zeroGroup = ⊤) (hs : R.lieSplitComponent = ⊥)
    (hδ : IsHarishChandraModuleOf R δ.toFrechet ρδ dδ) (f : TestFunction R χ)
    (hS : (integratedOperator δ μ f).toLinearMap.range ≤ harishChandraSpace R δ.toFrechet)
    (hT : (integratedOperator T μ f).toLinearMap.range ≤ harishChandraSpace R T₀)
    (hfin : FiniteDimensional ℂ (integratedOperator δ μ f).toLinearMap.range) :
    operatorTrace (integratedOperator T μ (R.fullSliceEnvelopingTest h₀ hs p.centerElement.val f)) =
      operatorTrace (integratedOperator δ μ f) := by
  let z := p.centerElement
  let P := harishChandraCenterAction R T₀ z
  have hcan := isHarishChandraModuleOf_harishChandra R δ.toFrechet
  refine operatorTrace_integratedOperator_of_projector δ T μ f _ p.admissible_image
    p.admissible_tensor hS hT hfin p.embedding p.injective ?_ ?_ P p.idempotent p.range_eq ?_ ?_ ?_
  · intro k x
    rw [← show ρδ k x = harishChandraKAction R δ.toFrechet k x from
      Subtype.ext ((hδ.1 k x).trans (hcan.1 k x).symm)]
    exact p.compact_intertwines k x
  · intro X x
    rw [← hδ.lieAction_eq hcan]
    exact p.lie_intertwines X x
  · intro k x
    have h := rep_lift_eq R (isGKModule_harishChandra R T₀) k z.val x
    rw [innerTypeEnvelopingCenter 𝔸 G R hR (k : G) z.val z.property] at h
    exact h.symm
  · intro X x
    let D := lift ℂ (harishChandraLieAction R T₀)
    have hz : Commute z.val (ι ℂ X) := ((Subalgebra.mem_center_iff.mp z.property) _).symm
    have h := congrArg (fun A : Module.End ℂ (harishChandraSpace R T₀) => A x)
      ((hz.map D).eq)
    change D z.val (harishChandraLieAction R T₀ X x) =
      harishChandraLieAction R T₀ X (D z.val x)
    simpa only [D, Module.End.mul_apply, lift_ι_apply] using h
  · intro x y he
    exact R.integratedOperator_envelopingTest_apply_of_fullSlice T μ h₀ hs z.val f x.val y he

set_option backward.isDefEq.respectTransparency false in
/-- For a test in a finite continuous left compact type, the trace on the
tensoring image is the integral of the differentiated test against the tensor character. -/
theorem hasTraceOn_of_leftType
    (hR : R.IsInnerType) (h₀ : R.zeroGroup = ⊤) (hs : R.lieSplitComponent = ⊥)
    (hδ : IsHarishChandraModuleOf R δ.toFrechet ρδ dδ)
    {Θ : R.zeroGroup → ℂ} (hΘ : IsRegularCharacterFunction π χ μ Θ)
    {d : ℕ} (a : R.maximalCompact →* Matrix (Fin d) (Fin d) ℂ) (ha : Continuous a)
    (L : (Fin d → ℂ) →ₗ[ℂ] TestFunction R χ)
    (hL : ∀ (k : R.maximalCompact) (u : Fin d → ℂ) (g : R.zeroGroup),
      (L (a k *ᵥ u)).val g = (L u).val ((k : G)⁻¹ * g)) (u : Fin d → ℂ) :
    HasTraceOn δ.action R.zeroGroup μ (L u).val
      (∫ g : R.zeroGroup, (R.fullSliceEnvelopingTest h₀ hs p.centerElement.val (L u)).val g *
        (Θ g * Matrix.trace (F.finiteDimensionalMatrix (g : G))) ∂μ) := by
  let q := R.fullSliceEnvelopingTest h₀ hs p.centerElement.val (L u)
  obtain ⟨hfin, hδrange⟩ :=
    integratedOperator_range_of_leftType δ μ a L hL ha p.admissible_image u
  have hTrange := (integratedOperator_range_of_leftType T μ a L hL ha p.admissible_tensor u).2
  have ht := p.operatorTrace_fullSliceEnvelopingTest hR h₀ hs hδ (L u) hδrange hTrange hfin
  have hΘT := R.isRegularCharacterFunction_tensorFiniteDimensional F h₀ hs hΘ
  have hq := (hasTraceOn_iff_integratedOperator T μ q _).mp (hΘT.2.2 q.val q.property)
  apply (hasTraceOn_iff_integratedOperator δ μ (L u) _).mpr
  refine ⟨?_, ht.symm.trans hq.2⟩
  let B := integratedOperator δ μ (L u)
  let W := B.toLinearMap.range
  let : FiniteDimensional ℂ W := hfin
  let : CompleteSpace W := FiniteDimensional.complete ℂ W
  let D := B.codRestrict W (fun x => ⟨x, rfl⟩)
  have hB : W.subtypeL.comp D = B := by ext x; rfl
  change IsTraceClass B
  rw [← hB]
  exact (operatorTrace_finite_compression W.subtypeL D).1

end TensoringCharacterProjector

end Langlands.RealReductive
