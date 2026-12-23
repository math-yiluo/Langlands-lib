import Langlands.Covering.KazhdanPatterson.KPLeviSeparateCoefficients
import Langlands.TraceFormula.RestrictedTensor.LocalOperator
import Langlands.Representation.Smooth.SmoothPart.BasicProof

/-! # Passing a local convolution identity to a Hilbert realization of sections -/
noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson
open _root_.MeasureTheory HarmonicAnalysis TraceFormula.RestrictedTensor

variable {A G H : Type} [Group A] [Group G] [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {π : A →* (H →L[ℂ] H)} {Z : Type} [AddCommGroup Z] [Module ℂ Z]

/-- A space of sections with right translations and an equivariant map to a
Hilbert space. The evaluation at the identity and all its translates must
separate sections. -/
structure KPSectionRealization (π : A →* (H →L[ℂ] H)) (Z : Type) [AddCommGroup Z] [Module ℂ Z] where
  space : Type
  [add : AddCommGroup space]
  [moduleSpace : Module ℂ space]
  action : Representation ℂ A space
  eval : space →ₗ[ℂ] Z
  separate : ∀ x, (∀ a, eval (action a x) = 0) → x = 0
  realize : space →ₗ[ℂ] H
  equivariant : ∀ a x, realize (action a x) = π a (realize x)

attribute [instance] KPSectionRealization.add KPSectionRealization.moduleSpace

namespace KPSectionRealization
variable (P : KPSectionRealization π Z) (j : G →* A) (x : P.space)

/-- Restrict the section to the local factor after the translate `a`. -/
def slice (a : A) (g : G) : Z := P.eval (P.action (a * j g) x)

variable {P j x}

theorem fixed_of_slice (hj : IsCentralizerFactor j) (K : Subgroup G)
    (h : ∀ a, (∀ g, Commute a (j g)) → ∀ (k : K) g,
      P.slice j x a (g * k.val) = P.slice j x a g) : x ∈ fixedVectors (P.action.comp j) K := by
  intro k
  change P.action (j k.val) x = x
  apply sub_eq_zero.mp
  apply P.separate
  intro t
  obtain ⟨a,ha,g,rfl⟩ := hj t
  rw [map_sub,map_sub,sub_eq_zero,← Module.End.mul_apply,← map_mul,mul_assoc,← map_mul]
  exact h a ha k g

variable [TopologicalSpace G] [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  (μ : Measure G) [μ.IsHaarMeasure]

/-- Test the algebraic integrated action by all translated evaluations. -/
theorem integrated_of_slice (hj : IsCentralizerFactor j) (hsm : x ∈ smoothVectors (P.action.comp j))
    (f : SchwartzBruhat G) (c : ℂ)
    (h : ∀ a, (∀ g, Commute a (j g)) → ∀ g (L : Z →ₗ[ℂ] ℂ),
      (∫ y, f y * L (P.slice j x a (g * y)) ∂μ) = c * L (P.slice j x a g)) :
    Hecke.integratedAction μ (smoothPart (P.action.comp j)) (isSmooth_smoothPart _) f ⟨x,hsm⟩ =
      c • (⟨x,hsm⟩ : smoothVectors (P.action.comp j)) := by
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply P.separate
  intro t
  obtain ⟨a,ha,g,rfl⟩ := hj t
  apply (Module.forall_dual_apply_eq_zero_iff ℂ _).mp
  intro L
  let ℓ := ((L.comp P.eval).comp (P.action (a * j g))).comp (smoothVectors (P.action.comp j)).subtype
  rw [map_sub,map_sub,map_sub,sub_eq_zero]
  change ℓ (Hecke.integratedAction μ (smoothPart (P.action.comp j)) (isSmooth_smoothPart _) f
    ⟨x,hsm⟩) = ℓ (c • (⟨x,hsm⟩ : smoothVectors (P.action.comp j)))
  rw [Hecke.integratedAction_dual,map_smul,smul_eq_mul]
  refine Eq.trans ?_ (h a ha g L)
  apply integral_congr_ae
  filter_upwards with y
  change f y * L (P.eval (P.action (a * j g) (P.action (j y) x))) = _
  rw [← Module.End.mul_apply,← map_mul,mul_assoc,← map_mul]
  rfl

variable [CompleteSpace H] [SecondCountableTopology G]

/-- The same scalar acts on the realized vector by Bochner integration,
without extending the evaluation maps to the Hilbert completion. -/
theorem hecke_of_slice (hn : ∀ a y, ‖π a y‖ = ‖y‖) (hc : ∀ y, Continuous fun g => π (j g) y)
    (hj : IsCentralizerFactor j) (K : OpenSubgroup G)
    (hk : ∀ a, (∀ g, Commute a (j g)) → ∀ (k : K) g,
      P.slice j x a (g * k.val) = P.slice j x a g)
    (f : SchwartzBruhat G) (c : ℂ)
    (h : ∀ a, (∀ g, Commute a (j g)) → ∀ g (L : Z →ₗ[ℂ] ℂ),
      (∫ y, f y * L (P.slice j x a (g * y)) ∂μ) = c * L (P.slice j x a g)) :
    heckeOperator μ π j hn hc f (P.realize x) = c • P.realize x := by
  have hsm : x ∈ smoothVectors (P.action.comp j) := ⟨K,fixed_of_slice hj K.toSubgroup hk⟩
  let J := P.realize.comp (smoothVectors (P.action.comp j)).subtype
  have hJ : IsOccurrence π j (smoothPart (P.action.comp j)) J := fun g y => P.equivariant (j g) y.val
  exact (heckeOperator_occurrence μ π j hn hc (isSmooth_smoothPart _) hJ f ⟨x,hsm⟩).trans
    ((congrArg J (integrated_of_slice μ hj hsm f c h)).trans (map_smul J c _))

end KPSectionRealization
end Langlands.KazhdanPatterson
