import Langlands.Representation.RealReductive.FaceExpansionRayLimit
import Langlands.Representation.RealReductive.ParabolicEvaluation
import Langlands.Representation.RealReductive.ZeroLeviLieAlgebraProof

/-! # Right Levi derivatives of normalized Hilbert coefficient samples -/

set_option autoImplicit false

noncomputable section

open scoped InnerProductSpace

namespace Langlands.RealReductive.CoefficientExpansion

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R}

/-- In the right derivative of a normalized coefficient sample the Lie algebra
acts on the compact translate of the source vector. Applying the inverse compact
factor gives the new source vector with the compact factors held fixed. -/
def NormalizedFaceRightCoefficientDerivativeStatement : Prop :=
  ∀ (π : HilbertRepresentation.{v, w} G) (x : π.Space)
    (y : harishChandraSpace R π.toFrechet) (k₁ k₂ : R.maximalCompact)
    (m : P.zeroLeviSubgroup) (X : P.zeroLevi.lieAlgebra) (H : P.splitPart),
    let kAct := harishChandraKAction R π.toFrechet
    let D := P.zeroLeviLieMap zeroLeviLieAlgebra X
    let z := kAct k₂⁻¹ (harishChandraRealDerivative R π.toFrechet D (kAct k₂ y))
    let f : G → ℂ := fun a => ⟪x, π.action a y.val⟫_ℂ
    let g : G → ℂ := fun a => ⟪x, π.action a z.val⟫_ℂ
    ∀ r : ℝ, HasDerivAt (fun s : ℝ =>
      normalizedFaceValue f (k₁, m * P.zeroLevi.exp (s • X), k₂) H r)
      (normalizedFaceValue g (k₁, m, k₂) H r) 0

theorem normalizedFaceRightCoefficientDerivative :
    NormalizedFaceRightCoefficientDerivativeStatement (P := P) := by
  intro π x y k₁ k₂ m X H kAct D z f g r
  let p : G := (k₁ : G) * P.splitPartExp (r • H) * (m : G)
  let c : ℂ := Complex.exp (↑(P.rho H * r) : ℂ)
  let yK := kAct k₂ y
  let dy := harishChandraRealDerivative R π.toFrechet D yK
  let ℓ : StrongDual ℂ π.Space := innerSL ℂ x
  have hDeriv : HasDerivAt (fun s : ℝ => c * ⟪x, π.action (p * R.exp (s • D)) yK.val⟫_ℂ)
      (c * ⟪x, π.action p dy.val⟫_ℂ) 0 :=
    ((hasLieDerivativeFrechet_of_mem yK.property.2 D).hasDerivAt ℓ p).const_mul c
  have hf (s : ℝ) :
      normalizedFaceValue f (k₁, m * P.zeroLevi.exp (s • X), k₂) H r =
        c * ⟪x, π.action (p * R.exp (s • D)) yK.val⟫_ℂ := by
    have hExp : (P.zeroLevi.exp (s • X) : G) = R.exp (s • D) := by
      rw [← P.exp_zeroLeviLieMap zeroLeviLieAlgebra, map_smul]
    change c * ⟪x, π.action (((k₁ : G) * P.splitPartExp (r • H)) *
        ((m : G) * (P.zeroLevi.exp (s • X) : G)) * (k₂ : G)) y.val⟫_ℂ = _
    rw [← mul_assoc ((k₁ : G) * P.splitPartExp (r • H)) (m : G), hExp]
    change c * ⟪x, π.action ((p * R.exp (s • D)) * (k₂ : G)) y.val⟫_ℂ = _
    rw [map_mul]
    rfl
  have hg : normalizedFaceValue g (k₁, m, k₂) H r = c * ⟪x, π.action p dy.val⟫_ℂ := by
    have hπ : π.action (p * (k₂ : G)) * π.action ((k₂⁻¹ : R.maximalCompact) : G) =
        π.action p := by
      rw [← map_mul, mul_assoc, Subgroup.coe_inv, mul_inv_cancel, mul_one]
    exact congrArg (fun A : π.Space →L[ℂ] π.Space => c * ⟪x, A dy.val⟫_ℂ) hπ
  rw [hg]
  exact hDeriv.congr_of_eventuallyEq (Filter.Eventually.of_forall hf)

end Langlands.RealReductive.CoefficientExpansion
