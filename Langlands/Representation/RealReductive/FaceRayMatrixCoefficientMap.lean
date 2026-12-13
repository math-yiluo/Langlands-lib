import Langlands.Representation.RealReductive.CoefficientAsymptoticsInputs
import Langlands.Representation.RealReductive.FaceRayFamilyRelations
import Langlands.Representation.RealReductive.NormalizedFaceRightCoefficientDerivative

/-! # The grouped face-ray coefficient map of a representation -/

noncomputable section

open scoped InnerProductSpace

set_option autoImplicit false

namespace Langlands.RealReductive.CoefficientExpansion

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P₀ : ParabolicPair R)

private abbrev FaceParameters (P : ParabolicPair R) :=
  R.maximalCompact × P.zeroLeviSubgroup × R.maximalCompact

/-- For a fixed test vector and an imaginary ray frequency, extraction of
grouped face-ray coefficients is linear in the Harish-Chandra source vector.
It preserves pointwise identities of normalized coefficients, is continuous
on the zero Levi, and intertwines the zero-Levi directional derivatives
when the right compact factor is the identity. -/
def FaceRayMatrixCoefficientMapStatement : Prop :=
  ∀ (hmin : P₀.IsMinimal) {H₀ : P₀.splitPart} (hH₀ : H₀ ∈ P₀.closedPositiveChamber),
    let P := P₀.chamberPointParabolic hmin H₀
    let h := P₀.chamberPointStandardFace hmin hH₀
    ∀ (π : HilbertRepresentation.{v, w} G), π.IsUnitary → IsAdmissibleLC π.action R.maximalCompact →
    let V := harishChandraSpace R π.toFrechet
    ∀ (x : V),
      let f (y : V) (g : G) := @inner ℂ π.Space _ x.val (π.action g y.val)
      ∀ (E : ∀ y, CompatibleFaceExpansion h (f y)) (H : P.splitPart) (hH : H ∈ P.openPositiveChamber),
        ∀ (ζ : ℂ), ζ.re = 0 → ∀ (k : ℕ),
          ∃ L : V →ₗ[ℂ] FaceParameters P → ℂ,
            (∀ y a, L y a = (E y).neutralRayCoeff hH ζ k a) ∧
            (∀ y k₁ k₂, Continuous (fun m => L y (k₁, m, k₂))) ∧
            (∀ y z a b, (∀ t, normalizedFaceValue (f y) a H t = normalizedFaceValue (f z) b H t) →
              L y a = L z b) ∧
            ∀ y k₁ m (X : P.zeroLevi.lieAlgebra),
              HasDerivAt (fun s : ℝ => L y (k₁, m * P.zeroLevi.exp (s • X), 1))
                (L (harishChandraRealDerivative R π.toFrechet
                  (P.zeroLeviLieMap zeroLeviLieAlgebra X) y) (k₁, m, 1)) 0

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2200000 in
theorem faceRayMatrixCoefficientMap : FaceRayMatrixCoefficientMapStatement.{u, v, w} P₀ := by
  intro hmin H₀ hH₀ P h π hu ha V x f E H hH ζ hζ k
  let a (y : V) (p : FaceParameters P) (t : ℝ) := normalizedFaceValue (f y) p H t
  let q (y : V) (p : FaceParameters P) := (E y).neutralRayCoeff hH ζ k p
  have hK (y : V) : IsKBifiniteFunction R (f y) :=
    isKBifiniteFunction_coefficient π (fun g => hu g) x.val y.val
      (HarishChandraSpace.kFinite (R := R) (π := π.toFrechet) x.property)
      (HarishChandraSpace.kFinite (R := R) (π := π.toFrechet) y.property)
  let rel {ι : Type} [Fintype ι] (Y : ι → V) :=
    faceRayFamilyRelations P₀ hmin hH₀ π hu ha (fun _ => x.val) Y (fun j => hK (Y j))
      (fun j => E (Y j)) H hH ζ hζ k
  have hadd (y z : V) (p : FaceParameters P) : q (y + z) p = q y p + q z p := by
    let Y : Fin 3 → V := ![y + z, y, z]
    let c : Fin 3 → ℂ := ![1, -1, -1]
    have hrel : (∑ j, c j * q (Y j) p) = 0 :=
      (rel Y).2.1 (fun _ => p) c fun t => by
        change (∑ j, c j * a (Y j) p t) = 0
        rw [Fin.sum_univ_three]
        change 1 * a (y + z) p t + (-1) * a y p t + (-1) * a z p t = 0
        simp only [one_mul, neg_mul, a, normalizedFaceValue, f,
          Submodule.coe_add, map_add, inner_add_right, mul_add]
        ring
    rw [Fin.sum_univ_three] at hrel
    change 1 * q (y + z) p + (-1) * q y p + (-1) * q z p = 0 at hrel
    linear_combination hrel
  have hsmul (c : ℂ) (y : V) (p : FaceParameters P) : q (c • y) p = c * q y p := by
    let Y (j : Bool) := if j then c • y else y
    let b (j : Bool) : ℂ := if j then 1 else -c
    have hrel : (∑ j, b j * q (Y j) p) = 0 :=
      (rel Y).2.1 (fun _ => p) b fun t => by
        change (∑ j, b j * a (Y j) p t) = 0
        simp only [Fintype.sum_bool, Y, b, Bool.false_eq_true, ite_false, ite_true,
          a, normalizedFaceValue, f, Submodule.coe_smul, map_smul, inner_smul_right, one_mul, neg_mul]
        ring
    simp only [Fintype.sum_bool, Y, b, Bool.false_eq_true, ite_false, ite_true, one_mul, neg_mul] at hrel
    linear_combination hrel
  let L : V →ₗ[ℂ] FaceParameters P → ℂ :=
    { toFun := q
      map_add' := fun y z => funext (hadd y z)
      map_smul' := fun c y => funext (hsmul c y) }
  refine ⟨L, fun _ _ => rfl, ?_, ?_, ?_⟩
  · intro y k₁ k₂
    exact (rel (fun _ : Unit => y)).1 () k₁ k₂
  · intro y z p p' hrel
    let Y (j : Bool) := if j then z else y
    let b (j : Bool) : ℂ := if j then -1 else 1
    let p₀ (j : Bool) := if j then p' else p
    have he : (∑ j, b j * q (Y j) (p₀ j)) = 0 :=
      (rel Y).2.1 p₀ b fun t => by
        change (∑ j, b j * a (Y j) (p₀ j) t) = 0
        simp [Y, b, p₀, a, hrel t]
    change q y p = q z p'
    simp only [Fintype.sum_bool, Y, b, p₀, Bool.false_eq_true, ite_false, ite_true, one_mul, neg_mul] at he
    linear_combination he
  · intro y k₁ m X
    let z := harishChandraRealDerivative R π.toFrechet (P.zeroLeviLieMap zeroLeviLieAlgebra X) y
    let Y (j : Bool) := if j then z else y
    have hD (t : ℝ) (m' : P.zeroLeviSubgroup) :
        HasDerivAt (fun s : ℝ => a (Y false) (k₁, m' * P.zeroLevi.exp (s • X), 1) t)
          (a (Y true) (k₁, m', 1) t) 0 := by
      simpa [a, f, Y, z] using
        normalizedFaceRightCoefficientDerivative (P := P) π x.val y k₁ 1 m' X H t
    exact (rel Y).2.2 false true k₁ 1 k₁ 1 X hD m

end Langlands.RealReductive.CoefficientExpansion
