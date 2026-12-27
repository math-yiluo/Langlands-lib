import Langlands.Endoscopy.TransferFactor.ArchCentralInterpolationDual
import Langlands.Endoscopy.Transfer.ArchimedeanOrbitalProof

/-! # Testing joint interpolation on matching local pairs -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj ContDiff Manifold
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Endoscopy.TransferFactor.ArchCentral

/-- A finite relation between row vectors on two test spaces can be collected
into a single matching pair by linearity. -/
theorem Interpolates.sum_iff {X Y R : Type*}
    [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
    (S : X →ₗ[ℂ] (R → ℂ)) (T : Y →ₗ[ℂ] (R → ℂ))
    (d : X →ₗ[ℂ] ℂ) (e : Y →ₗ[ℂ] ℂ) :
    Interpolates (Sum.elim S T) (Sum.elim d e) ↔ ∀ x y, S x = T y → d x = e y := by
  constructor
  · exact fun h x y he => h.eq (x := .inl x) (y := .inr y) he
  intro h
  apply iff_relations.mpr
  intro s a ha
  let p : X ⊕ Y → X := Sum.elim id (fun _ => 0)
  let q : X ⊕ Y → Y := Sum.elim (fun _ => 0) id
  have hrow (z : X ⊕ Y) : S (p z) + T (q z) = Sum.elim S T z := by
    cases z <;> simp [p, q]
  have hval (z : X ⊕ Y) : d (p z) + e (q z) = Sum.elim d e z := by
    cases z <;> simp [p, q]
  have hm : S (∑ z : s, a z • p z.val) = T (-(∑ z : s, a z • q z.val)) := by
    rw [map_neg, ← add_eq_zero_iff_eq_neg, map_sum, map_sum, ← Finset.sum_add_distrib]
    simp only [map_smul, ← smul_add, hrow]
    funext r
    simpa only [Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.zero_apply] using ha r
  have he := h _ _ hm
  rw [map_neg, ← add_eq_zero_iff_eq_neg, map_sum, map_sum, ← Finset.sum_add_distrib] at he
  simpa only [map_smul, smul_eq_mul, ← mul_add, hval] using he

open Langlands.Analysis GroupScheme SimultaneousTransfer Transfer.Archimedean
open GeometricTransfer GeometricTransfer.ArchIntegrals
open scoped SimultaneousTransfer.PointInstances Transfer.Archimedean

attribute [local instance] Chart.ga Chart.ha Chart.ja Chart.gx Chart.hx Chart.jx
  Chart.gt Chart.ht Chart.jt Chart.vg Chart.vs Chart.wg Chart.ws Chart.gc Chart.gl Chart.jc Chart.jl
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v
namespace Local
variable {Z : Type u} [Group Z] {K : Type v} [RCLike K] (L : Local Z K)

abbrev Src := ManifoldTestFunction 𝓘(ℝ, L.C.V) (rationalPoints L.C.G)
abbrev Tgt := ↥(auxiliaryTests L.C.S L.C.W)

theorem matches_iff_regular (f : L.Src) (g : L.Tgt) :
    Matches L.C.N L.C.D L.C.S L.C.b f g ↔ L.regular (.inl f) = L.regular (.inr g) := by
  constructor
  · exact fun h => funext fun r => ((h.2 r.δ).2.2 r.R r.T).symm
  intro h
  refine ⟨L.C.matchesAtOne.1, fun δ => ⟨(L.C.matchesAtOne.2 δ).1,
    (L.C.matchesAtOne.2 δ).2.1, fun R T => ?_⟩⟩
  exact (congrFun h ⟨δ, R, T⟩).symm

variable [FiniteDimensional ℝ L.C.V] [FiniteDimensional ℝ L.C.W]

def sourceForm : L.Src →ₗ[ℂ] (L.Row → ℂ) :=
  LinearMap.pi fun r => ∑ p ∈ r.R.reps,
    rawFactor L.C.N L.C.b r.δ.val p • integrateForms (L.C.D.orbit p).ν
      (restriction (rationalTwist L.C.α) p.val L.C.D.ω
        (manifoldTestFunctions 𝓘(ℝ, L.C.V) (rationalPoints L.C.G)))
      (orbitalIntegrals.1 L.C.G L.C.V L.C.α L.C.D p)

def targetForm : L.Tgt →ₗ[ℂ] (L.Row → ℂ) :=
  LinearMap.pi fun r => ∑ p ∈ r.T.reps,
    integrateForms (L.C.S.orbit p).ν (restriction (rationalTwist L.C.φ) p.val 1
      (auxiliaryTests L.C.S L.C.W))
      ((orbitalIntegrals.2 L.C.H L.C.J L.C.W L.C.β L.C.φ L.C.E L.C.S).1 p)

omit [FiniteDimensional ℝ L.C.W] in
theorem sourceForm_apply (f : L.Src) : L.sourceForm f = L.regular (.inl f) := by
  funext r
  simp only [sourceForm, LinearMap.pi_apply, LinearMap.sum_apply, LinearMap.smul_apply,
    smul_eq_mul]
  rfl

omit [FiniteDimensional ℝ L.C.V] in
theorem targetForm_apply (g : L.Tgt) : L.targetForm g = L.regular (.inr g) := by
  funext r
  simp only [targetForm, LinearMap.pi_apply, LinearMap.sum_apply]
  rfl

theorem interpolates_iff_matches (d : L.Src →ₗ[ℂ] ℂ) (e : L.Tgt →ₗ[ℂ] ℂ) :
    Interpolates L.regular (Sum.elim d e) ↔
      ∀ f g, Matches L.C.N L.C.D L.C.S L.C.b f g → d f = e g := by
  have hr : L.regular = Sum.elim L.sourceForm L.targetForm := by
    funext x
    cases x with
    | inl f => exact (L.sourceForm_apply f).symm
    | inr g => exact (L.targetForm_apply g).symm
  rw [hr, Interpolates.sum_iff]
  simp only [matches_iff_regular, sourceForm_apply, targetForm_apply]

theorem Model.existsUnique_iff_matches {L : Local Z K}
    [FiniteDimensional ℝ L.C.V] [FiniteDimensional ℝ L.C.W] (B : L.Model)
    (hb : FactorLaw L.C.N L.C.D L.C.S L.C.b) (d : L.Src →ₗ[ℂ] ℂ) (e : L.Tgt →ₗ[ℂ] ℂ) :
    (∃! D : B.Space →ₗ[ℂ] ℂ, ∀ x, D (B.sampleClass x) = Sum.elim d e x) ↔
      ∀ f g, Matches L.C.N L.C.D L.C.S L.C.b f g → d f = e g :=
  (B.interpolates_iff hb _).symm.trans (L.interpolates_iff_matches d e)

end Local
end Langlands.Endoscopy.TransferFactor.ArchCentral
