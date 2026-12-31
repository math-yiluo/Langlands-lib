import Langlands.Endoscopy.EllipticSL2.MixedProductSampling

/-! # Finite comparisons within a prescribed family of mixed tests -/

noncomputable section
open scoped QuadraticAlgebra MatrixGroups
open MeasureTheory Langlands.HarmonicAnalysis Langlands.Global

namespace Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic.Mixed
open Cone
set_option autoImplicit false
attribute [local instance] extensionTopology extension_moduleTopology extension_ring extension_t2
attribute [local instance high] torusTopology

section
variable {X Y ι : Type*}

private def onSums (P : X → Y →₀ ℂ) : (Y → ℂ) →ₗ[ℂ] (X → ℂ) where
  toFun f x := Finsupp.linearCombination ℂ f (P x)
  map_add' f g := by
    funext x
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Pi.add_apply, smul_add,
      Finset.sum_add_distrib]
  map_smul' a f := by
    funext x
    simp only [Finsupp.linearCombination_apply, Finsupp.sum, Pi.smul_apply, RingHom.id_apply,
      smul_eq_mul, Finset.mul_sum, mul_left_comm]

/-- Select indices inside the given family of sums, which need not span the test space. -/
theorem sample_sums [Fintype ι] (F : ι → Y → ℂ) (P : X → Y →₀ ℂ) :
    ∃ n ≤ Fintype.card ι, ∃ R : Fin n → X, ∀ f ∈ Submodule.span ℂ (Set.range F),
      ∀ g ∈ Submodule.span ℂ (Set.range F),
        (∀ i, Finsupp.linearCombination ℂ f (P (R i)) = Finsupp.linearCombination ℂ g (P (R i))) →
        ∀ x, Finsupp.linearCombination ℂ f (P x) = Finsupp.linearCombination ℂ g (P x) := by
  obtain ⟨n, hn, R, L, he⟩ := sample_span (onSums P ∘ F)
  have h (f) (hf : f ∈ Submodule.span ℂ (Set.range F)) :
      onSums P f ∈ Submodule.span ℂ (Set.range (onSums P ∘ F)) := by
    rw [Set.range_comp, ← Submodule.map_span]
    exact ⟨f, hf, rfl⟩
  refine ⟨n, hn, R, fun f hf g hg eq x => ?_⟩
  change onSums P f x = onSums P g x
  have ec : onSums P f ∘ R = onSums P g ∘ R := funext eq
  rw [he _ (h f hf) x, he _ (h g hg) x, ec]

end

variable {K : Type} [Field K] [NumberField K] {I J H X : Type*} (r : I ↪ RealPlace K)
  {d : K} {S : Finset (FinitePlace K)} {W : Set (Coordinates S)}
  (U : Finset K) (V : Finset (Scalars S))
  [Fintype I] [DecidableEq I] [Fintype J]
  [∀ i, Fact (¬ IsSquare (radicands r d i))]
  [∀ v : S, Fact (¬ IsSquare (FiniteSheets.radicand v.val d))]
  (N : Choices d S) (a t : I → ℝˣ) [MeasurableSpace (SL(2, ℝ))] [BorelSpace (SL(2, ℝ))]
  [∀ i, MeasurableSpace (Torus (radicands r d i))]
  (μ : I → Measure (SL(2, ℝ))) [∀ i, (μ i).IsHaarMeasure]
  (dt : ∀ i, Measure (Torus (radicands r d i)))
  {z : J → Points (radicands r d)} (hz : ∀ j i, (z j i).val.val.im = 0) (A : Measures hz)
  {P : X → Source I S →₀ ℂ} {Q : X → Target r d S →₀ ℂ} {n : ℕ} {R : Fin n → X}

/-- Equality at `R` determines equality on `P` for all expansions within the bounds. -/
def Samples (W : Set (Coordinates S)) (P : X → Source I S →₀ ℂ) (R : Fin n → X) : Prop :=
  ∀ (b b' : Row d W →₀ ℂ) p p', TraceSupport U V b p → TraceSupport U V b' p' →
    (∀ i, Finsupp.linearCombination ℂ (orbitalExpansion r b N a t μ dt hz A p) (P (R i)) =
      Finsupp.linearCombination ℂ (orbitalExpansion r b' N a t μ dt hz A p') (P (R i))) →
    ∀ x, Finsupp.linearCombination ℂ (orbitalExpansion r b N a t μ dt hz A p) (P x) =
      Finsupp.linearCombination ℂ (orbitalExpansion r b' N a t μ dt hz A p') (P x)

theorem exists_references (W : Set (Coordinates S)) (P : X → Source I S →₀ ℂ) :
    ∃ n ≤ U.card + Fintype.card J * (2 ^ Fintype.card I * V.card),
      ∃ R : Fin n → X, Samples r U V N a t μ dt hz A W P R := by
  obtain ⟨n, hn, R, h⟩ := sample_sums (traceEntry r U V N a t μ dt hz A W) P
  refine ⟨n, ?_, R, fun b b' p p' hb hb' =>
    h _ (orbitalExpansion_mem r U V N a t μ dt hz A hb)
      _ (orbitalExpansion_mem r U V N a t μ dt hz A hb')⟩
  simpa only [Fintype.card_sum, Fintype.card_prod, Fintype.card_fun, Fintype.card_bool,
    Fintype.card_coe] using hn

variable [DecidableEq J] [Fintype H] (π : H → J)
  {b b' : Row d W →₀ ℂ} {p : J → (I → Bool) → LocalRow d W →₀ ℂ}
  {c : H → LocalRow d W →₀ ℂ}

/-- Combine all lifts over each central tuple before imposing the finite trace bound. -/
def TargetTraceSupport (b : Row d W →₀ ℂ) (c : H → LocalRow d W →₀ ℂ) : Prop :=
  (b.mapDomain halfTrace).support ⊆ U ∧
    ∀ j, ((gather π 1 c j).mapDomain finiteTrace).support ⊆ V

omit [DecidableEq I] [Fintype J] [∀ v : S, Fact (¬ IsSquare (FiniteSheets.radicand v.val d))] in
theorem TargetTraceSupport.calibrated (h : TargetTraceSupport U V π b c)
    (hp : CalibratedOrbits r a t μ dt π hz A p c) : TraceSupport U V b p := by
  refine ⟨h.1, fun j e => ?_⟩
  rw [(calibratedOrbits_iff r a t μ dt π c hz A p).mp hp, Finsupp.mapDomain_smul]
  exact Finsupp.support_smul.trans (h.2 j)

variable [Nonempty I] [Fact (¬ IsSquare d)] (hW : IsOpen W)
  (hs : Samples r U V N a t μ dt hz A W P R)
  (he : ∀ x, RegularAgreement r N a t μ dt W (P x) (Q x))

include hW hs he in
theorem Samples.compare_iff (hb : TraceSupport U V b p) (hc : TargetTraceSupport U V π b' c) :
    (∀ x, Finsupp.linearCombination ℂ (orbitalExpansion r b N a t μ dt hz A p) (P x) =
      Finsupp.linearCombination ℂ (expansion r π c b' z) (Q x)) ↔
    ∀ i, Finsupp.linearCombination ℂ (orbitalExpansion r b N a t μ dt hz A p) (P (R i)) =
      Finsupp.linearCombination ℂ (expansion r π c b' z) (Q (R i)) := by
  obtain ⟨p', hp', _⟩ := existsUnique_calibratedOrbits r a t μ dt π c hz A
  have eq (x : X) := (regularAgreement_iff_expansions r π c N a t μ dt hz A p' hp'
    hW (P x) (Q x)).mp (he x) b'
  simp only [← eq]
  exact ⟨fun h i => h (R i), hs b b' p p' hb (hc.calibrated r U V a t μ dt hz A π hp')⟩

end Langlands.Endoscopy.EllipticSL2.RealSheets.ProductRows.Arithmetic.Mixed
