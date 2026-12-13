import Langlands.Representation.RealReductive.AdmissibleKFiniteSmooth
import Langlands.Representation.RealReductive.DiscreteSeriesTemperedPairing
import Langlands.Representation.RealReductive.SliceSchwartzTest

/-! # Inverse coefficients and their mixed derivatives on the zero group -/

noncomputable section

set_option autoImplicit false

open MeasureTheory Langlands.Analysis
open scoped InnerProductSpace ContDiff ENNReal Manifold ComplexConjugate

namespace Langlands.RealReductive

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {π : HilbertRepresentation.{v,w} G}

namespace RealReductiveGroup

/-- The inverse coefficient of two vectors restricted to the zero group. -/
def inverseCoefficient (R : RealReductiveGroup 𝔸 G) (π : HilbertRepresentation.{v,w} G)
    (x y : π.Space) (g : R.zeroGroup) : ℂ :=
  ⟪x, π.action (g : G)⁻¹ y⟫_ℂ

/-- For a unitary restriction, the inverse coefficient is the complex conjugate of
an ordinary coefficient with the arguments interchanged. -/
theorem inverseCoefficient_eq_conj (hU : IsUnitaryOnZeroGroup R π)
    (x y : π.Space) (g : R.zeroGroup) :
    R.inverseCoefficient π x y g = conj ⟪y, π.action (g : G) x⟫_ℂ := by
  rw [inverseCoefficient, inner_action_inv_right hU, inner_conj_symm]

/-- Normalization multiplies the diagonal inverse coefficient by the formal degree. -/
theorem normalizedInverseCoefficient_eq_smul (R : RealReductiveGroup 𝔸 G) (x : π.Space) (d : ℝ) :
    R.normalizedInverseCoefficient π x d = (d : ℂ) • R.inverseCoefficient π x x := rfl

private theorem direction (hI : R.IsInnerType) (X : R.zeroGroupLieAlgebra) :
    ∃ Y : R.lieAlgebra, ∀ t : ℝ, (R.zeroGroupExp (t • X) : G) = R.exp (t • Y) := by
  let Z : (R.zeroReductive hI).lieAlgebra := X
  refine ⟨R.zeroLieInclusion hI Z, fun t => ?_⟩
  exact (R.coe_exp_zeroReductive hI (t • Z)).trans
    (congrArg R.exp ((R.zeroLieInclusion hI).map_smul t Z))

/-- A mixed invariant derivative of an inverse coefficient of Harish-Chandra
vectors is again such a coefficient. -/
theorem mixedInvariantDerivative_inverseCoefficient (hI : R.IsInnerType) (hU : IsUnitaryOnZeroGroup R π)
    (left right : List R.zeroGroupLieAlgebra) {x y : π.Space}
    (hx : x ∈ harishChandraSpace R π.toFrechet) (hy : y ∈ harishChandraSpace R π.toFrechet) :
    ∃ x' : π.Space, x' ∈ harishChandraSpace R π.toFrechet ∧
      ∃ y' : π.Space, y' ∈ harishChandraSpace R π.toFrechet ∧
      R.mixedInvariantDerivative left right (R.inverseCoefficient π x y) =
        R.inverseCoefficient π x' y' := by
  induction left with
  | nil =>
    induction right with
    | nil => exact ⟨x, hx, y, hy, rfl⟩
    | cons X right ih =>
      obtain ⟨a, ha, b, hb, e⟩ := ih
      obtain ⟨Y, hY⟩ := direction hI X
      refine ⟨a, ha, _, HarishChandraSpace.lieDerivative_mem (-Y) hb, ?_⟩
      rw [show R.mixedInvariantDerivative [] (X :: right) _ =
        R.rightInvariantDerivative X (R.mixedInvariantDerivative [] right
          (R.inverseCoefficient π x y)) from rfl, e]
      funext g
      have hd : HasDerivAt (fun t : ℝ => ⟪a, π.action ((g : G)⁻¹ * R.exp (t • -Y)) b⟫_ℂ)
          ⟪a, π.action (g : G)⁻¹ (lieDerivativeFrechet R π.toFrechet (-Y) b)⟫_ℂ 0 :=
        hasDerivAt_orbitCoefficientFrechet (π := π.toFrechet) hb.2
          (innerSL ℂ a : StrongDual ℂ π.Space) [] (-Y) (g : G)⁻¹
      simpa only [rightInvariantDerivative, inverseCoefficient, Subgroup.coe_mul, mul_inv_rev, hY, smul_neg,
        R.exp_neg] using hd.deriv
  | cons X left ih =>
    obtain ⟨a, ha, b, hb, e⟩ := ih
    obtain ⟨Y, hY⟩ := direction hI X
    refine ⟨_, HarishChandraSpace.lieDerivative_mem Y ha, b, hb, ?_⟩
    rw [show R.mixedInvariantDerivative (X :: left) right _ =
      R.leftInvariantDerivative X (R.mixedInvariantDerivative left right
        (R.inverseCoefficient π x y)) from rfl, e]
    funext g
    have hd : HasDerivAt (fun t : ℝ => ⟪b, π.action ((g : G) * R.exp (t • Y)) a⟫_ℂ)
        ⟪b, π.action (g : G) (lieDerivativeFrechet R π.toFrechet Y a)⟫_ℂ 0 :=
      hasDerivAt_orbitCoefficientFrechet (π := π.toFrechet) ha.2
        (innerSL ℂ b : StrongDual ℂ π.Space) [] Y g
    simp only [leftInvariantDerivative, inverseCoefficient_eq_conj hU]
    simp only [Subgroup.coe_mul, hY]
    rw [inverseCoefficient_eq_conj hU (lieDerivativeFrechet R π.toFrechet Y a) b g]
    exact (Complex.conjCLE.hasFDerivAt.comp_hasDerivAt (0 : ℝ) hd).deriv

/-- Order-zero estimates on the Harish-Chandra space suffice for all mixed
seminorms of an inverse coefficient of two vectors in that space. -/
theorem schwartzSpace_inverseCoefficient_of_decay (hI : R.IsInnerType)
    (hU : IsUnitaryOnZeroGroup R π) (d : R.IwasawaCoordinates)
    (hDecay : ∀ a : π.Space, a ∈ harishChandraSpace R π.toFrechet →
      ∀ b : π.Space, b ∈ harishChandraSpace R π.toFrechet →
      ∀ r : ℝ, 0 ≤ r → HarishChandraSchwartz.nu
        (fun g : R.zeroGroup => sphericalXi d (g : G)) (fun g => R.cartanLength (g : G)) r
        (fun g => ⟪a, π.action (g : G) b⟫_ℂ) < ⊤)
    {x y : π.Space} (hx : x ∈ harishChandraSpace R π.toFrechet)
    (hy : y ∈ harishChandraSpace R π.toFrechet) :
    schwartzSpace d (R.inverseCoefficient π x y) := by
  constructor
  · let := moduleNormedRing 𝔸
    let := moduleNormedAlgebra 𝔸
    let := moduleNormedRing_completeSpace 𝔸
    let := R.expChartedSpace
    have hd := contMDiff_orbitCoefficientFrechet (π := π.toFrechet) hx.2
      (innerSL ℂ y : StrongDual ℂ π.Space) []
    have hc : ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞
        (fun g : G => Complex.conjCLE ⟪y, π.action g x⟫_ℂ) :=
      Complex.conjCLE.contDiff.contMDiff.comp hd
    rw [show R.inverseCoefficient π x y = _ from funext (inverseCoefficient_eq_conj hU x y)]
    exact R.isSmoothOnZeroGroup_of_contMDiff hI (R.contMDiff_restrict hI hc)
  · intro l r s hs
    obtain ⟨a, ha, b, hb, e⟩ := mixedInvariantDerivative_inverseCoefficient hI hU l r hx hy
    rw [schwartzDerivativeSeminorm, e]
    simpa only [HarishChandraSchwartz.nu, inverseCoefficient_eq_conj hU, ← ofReal_norm,
      Complex.norm_conj] using hDecay b hb a ha s hs

end RealReductiveGroup

end Langlands.RealReductive
