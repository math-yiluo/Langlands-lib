import Langlands.Representation.RealReductive.FaceRayPolynomialGrowth
import Langlands.Representation.RealReductive.ParabolicEvaluation
import Langlands.Representation.RealReductive.UnitaryCoefficientDerivative

/-! # Contracting directions in normalized face coefficients -/

set_option autoImplicit false

noncomputable section

open Filter
open scoped InnerProductSpace Topology

namespace Langlands.RealReductive.CoefficientExpansion

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R}

/-- Along an open face ray, the normalized coefficient of a source derivative
in a contracting direction tends to zero if the corresponding coefficient with
derivative on the test vector has a nonpositive face expansion. -/
def ContractingFaceRayCoefficientStatement : Prop :=
  ∀ (π : HilbertRepresentation.{v, w} G), π.IsUnitary →
    ∀ (x y : harishChandraSpace R π.toFrechet) (H : P.splitPart),
      H ∈ P.openPositiveChamber →
      ∀ (X : R.lieAlgebra) (α : ℝ), 0 < α → ⁅P.splitLieMap H, X⁆ = -α • X →
        ∀ m : P.zeroLeviSubgroup,
          let test := harishChandraRealDerivative R π.toFrechet (R.adjoint (m : G) X) x
          let source := harishChandraRealDerivative R π.toFrechet X y
          let g : G → ℂ := fun a => @inner ℂ π.Space _ test.val (π.action a y.val)
          let f : G → ℂ := fun a => @inner ℂ π.Space _ x.val (π.action a source.val)
          ∀ E : CoefficientExpansion P (R.maximalCompact × P.zeroLeviSubgroup × R.maximalCompact),
            E.IsFaceExpansion g → (∀ ν ∈ E.exponents, (ν H).re ≤ 0) →
            Tendsto (normalizedFaceValue f (1, m, 1) H) atTop (𝓝 0)

theorem contractingFaceRayCoefficient : ContractingFaceRayCoefficientStatement (P := P) := by
  intro π hu x y H hH X α hα hX m test source g f E hE hnonpos
  obtain ⟨C, hC, hpoly⟩ := faceRayPolynomialGrowth E g hE H hH hnonpos (1, m, 1)
  let D := E.degreeBound
  let Z := P.splitLieMap H
  let c (t : ℝ) := Complex.exp (↑(P.rho H * t) : ℂ)
  have hArg (t : ℝ) : (P.splitPartExp (t • H) : G) * (m : G) = (m : G) * R.exp (t • Z) := by
    have hc : Commute (m : G) (P.splitPartExp (t • H) : G) :=
      (P.commute_splitPartExp ⟨(m : G), m.property.1⟩ (t • H)).map P.leviSubgroup.subtype
    rw [← hc.eq, ← map_smul, P.coe_splitPartExp]
    rfl
  have hVal (q : G → ℂ) (t : ℝ) :
      normalizedFaceValue q (1, m, 1) H t = c t * q ((m : G) * R.exp (t • Z)) := by
    simp only [normalizedFaceValue, c, Subgroup.coe_one, one_mul, mul_one, hArg]
  have hb : ∀ᶠ t : ℝ in atTop,
      ‖c t * @inner ℂ π.Space _ test.val (π.action ((m : G) * R.exp (t • Z)) y.val)‖ ≤
        (C * (2 : ℝ) ^ D) * (t ^ (D : ℝ) * Real.exp (0 * t)) := by
    filter_upwards [hpoly, eventually_ge_atTop (1 : ℝ)] with t ht ht₁
    change ‖c t * g ((m : G) * R.exp (t • Z))‖ ≤ _
    rw [← hVal g t, zero_mul, Real.exp_zero, mul_one, Real.rpow_natCast]
    refine ht.trans ?_
    have hpow : (1 + |t|) ^ D ≤ (2 * t) ^ D := by
      rw [abs_of_pos (zero_lt_one.trans_le ht₁)]
      exact pow_le_pow_left₀ (by linarith) (by linarith) D
    simpa only [mul_pow, mul_assoc] using mul_le_mul_of_nonneg_left hpow hC
  have hlim := tendsto_normalized_coefficient_harishChandraRealDerivative_on_contracting_ray
    (π := π) (m : G) Z X α 0 y x c (C * (2 : ℝ) ^ D) (D : ℝ) hu hX hα hb
  exact hlim.congr fun t => (hVal f t).symm

end Langlands.RealReductive.CoefficientExpansion
