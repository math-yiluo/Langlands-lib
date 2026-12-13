import Langlands.Representation.RealReductive.FaceRayMatrixCoefficientMap
import Langlands.Representation.RealReductive.FaceRayPolynomialDegree

/-! # The submodule defined by a neutral polynomial bound -/

noncomputable section

open Polynomial Filter
open scoped Classical InnerProductSpace

set_option autoImplicit false

namespace Langlands.RealReductive.CoefficientExpansion

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P₀ P : ParabolicPair R}

private abbrev FaceParameters (P : ParabolicPair R) :=
  R.maximalCompact × P.zeroLeviSubgroup × R.maximalCompact

/-- In every open ray direction, grouped coefficients vanish above the
prescribed degree and at that degree outside the image of the prescribed
frequencies. -/
def CompatibleFaceExpansion.HasGroupedRayBound {h : P₀.StandardFace P} {f : G → ℂ}
    (C : CompatibleFaceExpansion h f) (arguments : Set (FaceParameters P))
    (d : ℕ) (frequencies : Set P.ComplexDual) : Prop :=
  ∀ (H : P.splitPart) (hH : H ∈ P.openPositiveChamber) (ζ : ℂ), ζ.re = 0 →
    ∀ k, (d < k ∨ (k = d ∧ ζ ∉ (fun ν : P.ComplexDual => ν H) '' frequencies)) →
      ∀ a ∈ arguments, C.neutralRayCoeff hH ζ k a = 0

theorem CompatibleFaceExpansion.hasNeutralPolynomialBound_iff_groupedRayBound
    {h : P₀.StandardFace P} {f : G → ℂ} (C : CompatibleFaceExpansion h f)
    (arguments : Set (FaceParameters P)) (d : ℕ) {frequencies : Set P.ComplexDual}
    (hfreq : frequencies.Finite) :
    C.face.HasNeutralPolynomialBound arguments d frequencies ↔
      C.HasGroupedRayBound arguments d frequencies := by
  constructor
  · intro hbound H hH ζ _ k hk a ha
    have hray := (C.face.hasNeutralPolynomialBound_iff_separatedRays C.faceNonpos arguments
      d frequencies Set.finite_empty).mp hbound H hH (Set.injOn_empty _)
    unfold neutralRayCoeff
    refine Finset.sum_eq_zero fun ν hν => ?_
    by_cases hνζ : ν H = ζ
    · rw [ite_eq_left hνζ]
      have h := hray ν ((C.finite_neutralExponents hH).mem_toFinset.mp hν) a ha
      rcases hk with hlt | ⟨rfl, hζ⟩
      · exact coeff_eq_zero_of_natDegree_lt (h.1.trans_lt hlt)
      · exact h.2 fun hf => hζ ⟨ν, hf, hνζ⟩
    · rw [ite_eq_right hνζ]
  · intro hbound
    have hreg : P.regularElement ∈ P.openPositiveChamber := fun _ hα => hα.2
    let B := C.face.neutralExponents P.regularElement ∪ frequencies
    have hB : B.Finite := (C.finite_neutralExponents hreg).union hfreq
    apply (C.face.hasNeutralPolynomialBound_iff_separatedRays C.faceNonpos arguments
      d frequencies hB).mpr
    intro H hH hsep ν hν a ha
    have hsub : C.face.neutralExponents H ⊆ B := by
      rw [C.face.neutralExponents_eq_of_nonpos C.faceNonpos hH hreg]
      exact Set.subset_union_left
    have he (k : ℕ) :
        C.neutralRayCoeff hH (ν H) k a = (C.face.rayPolynomial ν a H).coeff k :=
      C.neutralRayCoeff_eq_of_isolated hH hν.2 k a fun μ hμ hne hv =>
        (hne (hsep (hsub hμ) (hsub hν) hv)).elim
    refine ⟨natDegree_le_iff_coeff_eq_zero.mpr (fun k hk => ?_), fun hνf => ?_⟩
    · rw [← he]
      exact hbound H hH (ν H) hν.2 k (Or.inl hk) a ha
    · rw [← he]
      refine hbound H hH (ν H) hν.2 d (Or.inr ⟨rfl, ?_⟩) a ha
      rintro ⟨μ, hμ, hv⟩
      exact hνf (hsep (Set.mem_union_right _ hμ) (hsub hν) hv ▸ hμ)

/-- With the right compact factor fixed at one, a neutral degree and
support bound defines a source submodule stable under zero-Levi Lie
differentiation. The bound for all compact factors is equivalent to
membership of every right compact translate in that submodule. -/
def FaceRayBoundSubmoduleStatement (P₀ : ParabolicPair R) : Prop :=
  ∀ (hmin : P₀.IsMinimal) {H₀ : P₀.splitPart} (hH₀ : H₀ ∈ P₀.closedPositiveChamber),
    let P := P₀.chamberPointParabolic hmin H₀
    let h := P₀.chamberPointStandardFace hmin hH₀
    ∀ (π : HilbertRepresentation.{v, w} G), π.IsUnitary → IsAdmissibleLC π.action R.maximalCompact →
    let V := harishChandraSpace R π.toFrechet
    ∀ (x : V),
      let f (y : V) (g : G) := @inner ℂ π.Space _ x.val (π.action g y.val)
      ∀ (E : ∀ y, CompatibleFaceExpansion h (f y)) (d : ℕ) (frequencies : Set P.ComplexDual),
        frequencies.Finite →
        let I : Set (FaceParameters P) := Set.range fun p : R.maximalCompact × P.zeroLeviSubgroup =>
          (p.1, p.2, 1)
        ∃ W : Submodule ℂ V,
          (∀ y, y ∈ W ↔ (E y).face.HasNeutralPolynomialBound I d frequencies) ∧
          (∀ y, (E y).face.HasNeutralPolynomialBound Set.univ d frequencies ↔
            ∀ k : R.maximalCompact, harishChandraKAction R π.toFrechet k y ∈ W) ∧
          ∀ (X : P.zeroLevi.lieAlgebra) (y : V), y ∈ W →
            harishChandraRealDerivative R π.toFrechet (P.zeroLeviLieMap zeroLeviLieAlgebra X) y ∈ W

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2600000 in
theorem faceRayBoundSubmodule : FaceRayBoundSubmoduleStatement.{u, v, w} P₀ := by
  intro hmin H₀ hH₀ P h π hu ha V x f E d frequencies hfreq I
  let bound (y : V) := (E y).HasGroupedRayBound I d frequencies
  let extract (H : P.splitPart) (hH : H ∈ P.openPositiveChamber) (ζ : ℂ) (hζ : ζ.re = 0) (k : ℕ) :=
    faceRayMatrixCoefficientMap P₀ hmin hH₀ π hu ha x E H hH ζ hζ k
  let W : Submodule ℂ V :=
    { carrier := {y | bound y}
      zero_mem' := by
        intro H hH ζ hζ k _ a _
        obtain ⟨L, hL, _⟩ := extract H hH ζ hζ k
        rw [← hL, map_zero]
        rfl
      add_mem' := by
        intro y z (hy : bound y) (hz : bound z) H hH ζ hζ k hk a ha'
        obtain ⟨L, hL, _⟩ := extract H hH ζ hζ k
        rw [← hL, map_add, Pi.add_apply, hL, hL,
          hy H hH ζ hζ k hk a ha', hz H hH ζ hζ k hk a ha', add_zero]
      smul_mem' := by
        intro c y (hy : bound y) H hH ζ hζ k hk a ha'
        obtain ⟨L, hL, _⟩ := extract H hH ζ hζ k
        rw [← hL, map_smul, Pi.smul_apply, hL, hy H hH ζ hζ k hk a ha', smul_zero] }
  have hmem (y : V) : y ∈ W ↔ (E y).face.HasNeutralPolynomialBound I d frequencies :=
    ((E y).hasNeutralPolynomialBound_iff_groupedRayBound I d hfreq).symm
  have hshift (y : V) (k k₁ : R.maximalCompact) (m : P.zeroLeviSubgroup)
      (H : P.splitPart) (t : ℝ) :
      normalizedFaceValue (f (harishChandraKAction R π.toFrechet k y)) (k₁, m, 1) H t =
        normalizedFaceValue (f y) (k₁, m, k) H t := by
    simp only [normalizedFaceValue, f, Subgroup.coe_one, mul_one, map_mul]
    rfl
  have hright (y : V) (k k₁ : R.maximalCompact) (m : P.zeroLeviSubgroup)
      (H : P.splitPart) (hH : H ∈ P.openPositiveChamber) (ζ : ℂ) (hζ : ζ.re = 0) (n : ℕ) :
      (E (harishChandraKAction R π.toFrechet k y)).neutralRayCoeff hH ζ n (k₁, m, 1) =
        (E y).neutralRayCoeff hH ζ n (k₁, m, k) := by
    obtain ⟨L, hL, _, heq, _⟩ := extract H hH ζ hζ n
    rw [← hL, ← hL]
    exact heq _ _ _ _ (hshift y k k₁ m H)
  refine ⟨W, hmem, ?_, ?_⟩
  · intro y
    rw [(E y).hasNeutralPolynomialBound_iff_groupedRayBound Set.univ d hfreq]
    constructor
    · intro hy k
      change bound (harishChandraKAction R π.toFrechet k y)
      rintro H hH ζ hζ n hn _ ⟨⟨k₁, m⟩, rfl⟩
      exact (hright y k k₁ m H hH ζ hζ n).trans (hy H hH ζ hζ n hn (k₁, m, k) (Set.mem_univ _))
    · rintro hy H hH ζ hζ n hn ⟨k₁, m, k⟩ _
      exact (hright y k k₁ m H hH ζ hζ n).symm.trans
        (hy k H hH ζ hζ n hn (k₁, m, 1) ⟨(k₁, m), rfl⟩)
  · intro X y (hy : bound y)
    change bound (harishChandraRealDerivative R π.toFrechet (P.zeroLeviLieMap zeroLeviLieAlgebra X) y)
    rintro H hH ζ hζ n hn _ ⟨⟨k₁, m⟩, rfl⟩
    obtain ⟨L, hL, _, _, hD⟩ := extract H hH ζ hζ n
    have hzero (s : ℝ) : L y (k₁, m * P.zeroLevi.exp (s • X), 1) = 0 :=
      (hL _ _).trans (hy H hH ζ hζ n hn _ ⟨(k₁, m * P.zeroLevi.exp (s • X)), rfl⟩)
    rw [← hL]
    exact (hD y k₁ m X).unique ((hasDerivAt_const (0 : ℝ) (0 : ℂ)).congr_of_eventuallyEq
      (Eventually.of_forall hzero))

end Langlands.RealReductive.CoefficientExpansion
