import Langlands.Stabilization.Descent.DescentRatio
import Langlands.Stabilization.Descent.DescentAdjustment
import Langlands.Stabilization.Descent.DescentWeylComparison
import Langlands.Stabilization.Descent.DescentOrbit

/-! # The empty rational fibre and the transfer sum in MW VII.6.9 -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Stabilization.Descent

open TwistedElliptic DescentParameters DescentDiagram DescentSquare DescentGauge
open scoped RestrictedProduct

universe u

namespace DescentEmpty

variable {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {D : CoeffComplex Γ}
  {ι F : Type u} (target : ι → Set F)

/-- The global class of a geometric conjugator with fixed point and inner
comparison, and propagation of its local double orbits to the prescribed sets. -/
def LocalConditions {P : DescentPrimitive Γ} (M : DescentOrbit.Model P)
    (L : ι → DescentOrbit.Place M) : Prop :=
  ∀ y ∈ M.geometric, (∀ σ : Γ, σ • (y⁻¹ • M.η) = y⁻¹ • M.η) → M.Inner y →
    ∃ f : F, ∀ i, (L i).Matches y → f ∈ target i

/-- Geometric data for a corrected lift as in (10). The relative cocycle
in the centralizer torus is part of `W.Laws`, with pushforward `β`.
The Weyl action is matched on the centralizer after geometric correction. -/
def Geometry (R : Presentation D) (V β : Γ → R.S) (t : R.U) : Prop :=
  ∀ (a : R.S) (z : R.T), z ∈ R.Z → t / R.n (R.π a) = (R.n z)⁻¹ →
    R.ι (t / R.n (R.π a)) = R.θ z / z → (∀ σ, β σ / R.adjust V a σ ∈ R.proj.ker) →
    ∃ (P : DescentPrimitive Γ) (W : WeylData R P) (M : DescentOrbit.Model P)
      (L : ι → DescentOrbit.Place M),
      P.Points ∧ P.Principles ∧ W.Laws (R.adjust V a) β ∧ M.Laws ∧
      (∀ i, (L i).Laws) ∧ LocalConditions target M L

/-- Presentation of a common class in the first image by a pair and a
lifted torus cocycle, with the geometric inputs for its changes of lift. -/
def FirstImage (q : D.H0) : Prop :=
  ∃ (R : Presentation D) (x y : D.cycles) (V β : LocallyConstant Γ R.S) (t : R.U),
    R.Laws ∧ D.classOf x = q ∧ D.classOf y = q ∧
    (∀ σ, x.val.2.1 σ = R.proj (V σ)) ∧ x.val.2.2 = R.out t ∧
    (∀ σ, y.val.2.1 σ = R.proj (β σ)) ∧ y.val.2.2 = 1 ∧ Geometry target R V β t

/-- Rational classes satisfying the local requirements in and outside V. -/
def fibre : Set F := {f | ∀ i, f ∈ target i}

end DescentEmpty

/-- The transfer law and rational realization needed for the first
average, and the vanishing assertion of VII.6.9. -/
def DescentEmptyStatement : Prop :=
  DescentRootsStatement.{u} → DescentRatioStatement.{u} → DescentAdjustmentStatement.{u,u} →
  DescentGaugeStatement.{u} → DescentWeylComparisonStatement.{u} → DescentPrimitiveStatement.{u} →
  DescentOrbitStatement.{u,u} →
  ∀ {Γ : Type u} [Group Γ] [TopologicalSpace Γ] {D : CoeffComplex Γ} [Subsingleton D.A]
    [TopologicalSpace D.H0] {ι F : Type u} (target : ι → Set F)
    {Q₁ Q₂ Q₃ : Type u} [CommGroup Q₁] [CommGroup Q₂] [CommGroup Q₃]
    [TopologicalSpace Q₁] [TopologicalSpace Q₂] [TopologicalSpace Q₃]
    (q₁ : Q₁ →ₜ* D.H0) (q₂ : Q₂ →ₜ* D.H0) (q₃ : Q₃ →ₜ* D.H0)
    {M : ι → DescentSquare.{u}} (R : DescentAdjustment.Places M)
    {N : ∀ i, Subgroup (M i).target.H0} (reduce : Adeles M N →* D.H0)
    (B : ∀ i, (M i).Ambient) (rep : (∀ i, R.D i) → D.H0 → Prop),
    R.Laws → R.Transport B reduce rep →
    (∀ s, ∃ (x : Πʳ i, [R.G i, R.K i]) (a : Adeles M N),
      q₂ s = reduce a ∧ ∀ i, a i = R.f i (x i)) →
    (∀ t, ∃ (y : ∀ i, R.C i) (b : Adeles M N), q₃ t = reduce b ∧ ∀ i, b i = R.b i (y i)) →
    (∀ d b, R.Good d → rep d (q₁ b) → DescentEmpty.FirstImage (D := D) target (q₁ b)) →
    ∀ {P S A W J : Type u} [CommGroup P] [CommGroup S] [CommGroup A] [Fintype J]
      (p₁ : P →* S) (p₂ : P →* A) {X : W → Type u} [∀ w, CommGroup (X w)]
      (r : ∀ w, P →* X w) (Z : ∀ w, Subgroup (X w)) (s : S) (a : A)
      (e : J ≃ ↥(fibre p₁ p₂ r Z s a)) [Fintype (homogeneous p₁ p₂ r Z)]
      (dual : P →* (D.H0 →ₜ* ℂˣ)) (q : D.H0) (δ : J → ℂˣ),
      (∀ t, t ∈ imageGroup q₁ q₂ q₃ ↔ ∀ p ∈ homogeneous p₁ p₂ r Z, dual p t = 1) →
      (∀ j k, Nonempty (DescentRatio.Comparison q (dual (e j).val) (dual (e k).val) (δ j) (δ k))) →
      (Nonempty J → ∃ d, R.Good d ∧ rep d q) →
      let H := homogeneous p₁ p₂ r Z
      let Y := DescentEmpty.fibre target
      ∃ χ : H →* ℂˣ, (∀ p, χ p = dual p.val q) ∧
        (∀ j, ∃ E : H ≃ J, ∀ p, δ (E p) / δ j = (χ p)⁻¹) ∧
        (Nonempty J → (∀ p, χ p = 1) → Nonempty ↥Y) ∧
        (IsEmpty ↥Y → ∑ j, (δ j : ℂ) = 0)

end Langlands.Stabilization.Descent
