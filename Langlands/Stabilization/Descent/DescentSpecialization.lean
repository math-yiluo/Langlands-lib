import Langlands.Stabilization.Descent.DescentGerm
import Langlands.Stabilization.Descent.DescentLimit
import Mathlib.Topology.Algebra.RestrictedProduct.Basic
import Mathlib.Topology.Algebra.GroupWithZero

/-! # Evaluating the product of the new transfer constants in MW VII.7.2 -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Descent

open Global TwistedElliptic Filter _root_.Topology
open scoped Classical RestrictedProduct

namespace DescentSpecialization

variable {F : Type} [Field F] [NumberField F]

/-- A common perturbation of the matching local tuples in the selected set. -/
structure Arguments (V : Finset (Place F)) (D : Place F → DescentGerm.{0}) where
  X : Type
  l : Filter X
  nontrivial : l.NeBot
  argument : ∀ v, X → (D v).X
  small : ∀ v ∈ V, Tendsto (argument v) l (D v).l

variable {V : Finset (Place F)} {D : Place F → DescentGerm.{0}} (B : Arguments V D)

/-- The quotient measured on `V`. -/
def Arguments.ratio (x : B.X) : ℂˣ :=
  ∏ v ∈ V, (D v).twisted (B.argument v x) / (D v).descended (B.argument v x)

/-- The inputs of the comparison in VII.6.10 on the same perturbation.
`χ` records local character values at the outside components. -/
def Arguments.Comparison (χ : Place F → ℂˣ) : Prop :=
  ∃ (I : Type) (_ : Fintype I) (d : I → RootCharacter F) (A : TransferPerturbation d B.l),
    A.V = V ∧ (∀ v ∉ V, A.ω v = χ v) ∧
    ∃ (Γ : Type) (_ : Group Γ) (_ : TopologicalSpace Γ) (C E : CoeffComplex Γ)
      (_ : Subsingleton C.A) (_ : Subsingleton C.C) (_ : Subsingleton E.A)
      (q : C.Map E) (L : TransferLifts.{0,0} E) (P K : Type) (p₁ : P → K)
      (pair : P → E.H0 →* ℂˣ) (pairBar : K → C.H0 →* ℂˣ) (pj : P) (sBar : K),
      (∀ a, (pair a).comp q.onH0 = pairBar (p₁ a)) ∧ p₁ pj = sBar ∧
      ∀ z, A.Good z → ∃ (y : C.cycles) (x : E.cycles) (R : L.Representatives)
        (imp impBar : B.X → ℂˣ),
        (∀ σ, x.val.2.1 σ = L.π (R.V σ)) ∧ x.val.2.2 = L.ν R.c ∧
        (∀ σ, q.b (y.val.2.1 σ) = L.π (R.VBar σ)) ∧
        Tendsto imp B.l (𝓝 (pair pj (E.classOf x))⁻¹) ∧
        Tendsto impBar B.l (𝓝 (pairBar sBar (C.classOf y))⁻¹) ∧
        B.ratio =ᶠ[B.l] A.comparison z imp impBar

variable {G : Place F → Type} [∀ v, Group (G v)] (K : ∀ v, Subgroup (G v))

/-- Completing by one on `V` and away from finitely many auxiliary places. -/
def Outside (V : Finset (Place F)) (h : Πʳ v, [G v, K v]) : Prop :=
  (∀ v ∈ V, h v = 1) ∧ ∃ S : Finset (Place F), ∀ v ∉ S, h v = 1

end DescentSpecialization

open DescentSpecialization

/-- Evaluation of the product in VII.6.10 for a finitely supported outside
argument, including the completion of the product `u h[d]` in VII.7.2. -/
def DescentSpecializationStatement : Prop :=
  DescentGermStatement.{0} → DescentLimitStatement.{0,0} →
  ∀ {F : Type} [Field F] [NumberField F] (V : Finset (Place F))
    {G : Place F → Type} [∀ v, Group (G v)] (K : ∀ v, Subgroup (G v))
    (ω : (Πʳ v, [G v, K v]) →* ℂˣ) (u h : Πʳ v, [G v, K v]),
    Outside K V u → Outside K V h →
    let χ := fun v => ω (RestrictedProduct.mulSingle K v (u v * h v))
    (∏ᶠ v, if v ∈ V then 1 else χ v) = ω (u * h) ∧
    ∀ (D : Place F → DescentGerm.{0}) (B : Arguments V D) (δ : Place F → ℂˣ),
      (∀ v ∈ V, (D v).Law (δ v)) → B.Comparison χ →
      Tendsto B.ratio B.l (𝓝 (∏ v ∈ V, δ v)) ∧ (∏ v ∈ V, δ v) = ω (u * h)

end Langlands.Stabilization.Descent
