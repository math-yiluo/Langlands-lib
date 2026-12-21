import Langlands.Endoscopy.GenericIntertwining.ArchimedeanModels
import Langlands.Endoscopy.GenericIntertwining.WeylStepIntegral
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.MeasureTheory.Integral.Prod

/-! # Multiplication of absolutely convergent Weyl integrals on smooth real induction -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel

open Langlands.RealReductive MeasureTheory

universe u v b

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P Q S : ParabolicPair R}
  {σ : HilbertRepresentation.{v,b} P.zeroLeviSubgroup} {ν : P.ComplexDual}

abbrev radical (P : ParabolicPair R) := P.coverN (MonoidHom.id G)

theorem radical_invariant (F : P.normalizedInductionSmooth σ ν) (g : G) (n : radical P) :
    F.val (g * (n : G)) = F.val g := by
  have h := F.property.2 g 1 0 n
  rw [P.coverA_id_zero] at h
  simpa using h

namespace WeylLift

variable (w : WeylLift P Q)

abbrev domain := WeylQuotient (radical P) (radical Q) w.rep

/-- The integral of §1.7 in the convention `F(g) = f(g⁻¹)`. -/
def kernel (F : P.normalizedInductionSmooth σ ν) (g : G) : w.domain → σ.Space :=
  Quotient.lift (fun n : radical Q => F.val (g * (n : G)⁻¹ * w.rep)) (by
    intro x y h
    have hm := QuotientGroup.rightRel_apply.mp h
    change w.rep⁻¹ * ((y : G) * (x : G)⁻¹) * (w.rep⁻¹)⁻¹ ∈ radical P at hm
    rw [inv_inv] at hm
    have eq := radical_invariant F (g * (y : G)⁻¹ * w.rep) ⟨_, hm⟩
    dsimp only at eq ⊢
    convert eq using 2
    group)

theorem kernel_mk (F : P.normalizedInductionSmooth σ ν) (g : G) (n : radical Q) :
    w.kernel F g (Quotient.mk _ n) = F.val (g * (n : G)⁻¹ * w.rep) := rfl

/-- Absolute convergence in the inducing Hilbert space on the initial region. -/
def Realizes [MeasurableSpace w.domain] (μ : Measure w.domain) (J : w.Operator σ ν) : Prop :=
  ∀ (F : P.normalizedInductionSmooth σ ν) (g : G),
    Integrable (w.kernel F g) μ ∧ (∫ n, w.kernel F g n ∂μ) = (J F).val g

end WeylLift

/-- The multiplication chart uses representatives in the two target radicals.
The representative of the combined operator may have a right Levi discrepancy. -/
structure Product (a : WeylLift P Q) (b : WeylLift Q S) (w : WeylLift P S) where
  z : P.zeroLeviSubgroup
  rep : w.rep = b.rep * a.rep * (z : G)
  u : a.domain → radical Q
  v : b.domain → radical S
  section_u : ∀ x, Quotient.mk _ (u x) = x
  section_v : ∀ y, Quotient.mk _ (v y) = y
  mem : ∀ x y, b.rep * (u x : G) * b.rep⁻¹ * (v y : G) ∈ radical S

namespace Product

variable {a : WeylLift P Q} {b : WeylLift Q S} {w : WeylLift P S} (p : Product a b w)

def chart (t : a.domain × b.domain) : w.domain :=
  Quotient.mk _ (⟨_, p.mem t.1 t.2⟩ : radical S)

theorem kernel_chart (F : P.normalizedInductionSmooth σ ν) (g : G)
    (x : a.domain) (y : b.domain) :
    w.kernel F g (p.chart (x, y)) = σ.action p.z⁻¹
      (a.kernel F (g * (p.v y : G)⁻¹ * b.rep) x) := by
  rw [chart, WeylLift.kernel_mk]
  have hx := a.kernel_mk F (g * (p.v y : G)⁻¹ * b.rep) (p.u x)
  rw [p.section_u x] at hx
  rw [hx, ← ParabolicPair.apply_mul_of_mem_normalizedInductionSmooth F.property _ _ p.z.property]
  apply congrArg F.val
  change g * (b.rep * (p.u x : G) * b.rep⁻¹ * (p.v y : G))⁻¹ * w.rep = _
  rw [p.rep]
  group

variable [MeasurableSpace a.domain] [MeasurableSpace b.domain] [MeasurableSpace w.domain]
    {μ : Measure a.domain} {η : Measure b.domain} {ξ : Measure w.domain}
    [SFinite μ] [SFinite η]
    {J₁ : a.Operator σ ν} {J₂ : b.Operator (a.act σ) (a.parameter ν)} {J : w.Operator σ ν}

/-- Fubini in the multiplication chart. The Levi action occurs after both integrals. -/
theorem eq_comp (hc : MeasurePreserving p.chart (μ.prod η) ξ)
    (h₁ : a.Realizes μ J₁) (h₂ : b.Realizes η J₂) (h : w.Realizes ξ J)
    (F : P.normalizedInductionSmooth σ ν) (g : G) :
    (J F).val g = σ.action p.z⁻¹ ((J₂ (J₁ F)).val g) := by
  have hi := (h F g).1
  have hm := hi.aestronglyMeasurable
  rw [← hc.map_eq] at hm
  rw [← (h F g).2, ← hc.map_eq, integral_map hc.measurable.aemeasurable hm,
    integral_prod_symm (fun t => w.kernel F g (p.chart t)) (hc.integrable_comp_of_integrable hi),
    ← (h₂ (J₁ F) g).2,
    ← (σ.action p.z⁻¹).integral_comp_comm (h₂ (J₁ F) g).1]
  apply integral_congr_ae
  filter_upwards with y
  have hy := b.kernel_mk (J₁ F) g (p.v y)
  rw [p.section_v y] at hy
  rw [hy, ← (h₁ F _).2, ← (σ.action p.z⁻¹).integral_comp_comm (h₁ F _).1]
  apply integral_congr_ae
  filter_upwards with x
  exact p.kernel_chart F g x y

end Product
end Langlands.Endoscopy.GenericIntertwining.SmoothModel
