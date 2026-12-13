import Langlands.Representation.RealReductive.FaceRayGlobalPolynomialBound
import Langlands.Representation.RealReductive.FaceRayLeadingCoefficient
import Langlands.Representation.RealReductive.FaceRayTopFrequencySampling

/-! # A nonzero covariant highest neutral coefficient map -/

noncomputable section

open Filter Polynomial
open scoped InnerProductSpace Topology

set_option autoImplicit false

namespace Langlands.RealReductive.CoefficientExpansion

universe u v w i

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P₀ P : ParabolicPair R}

private abbrev FaceParameters (P : ParabolicPair R) :=
  R.maximalCompact × P.zeroLeviSubgroup × R.maximalCompact

private theorem exists_neutralPolynomialBound_with_nonzero_top {A : Type i}
    (E : CoefficientExpansion P A) (hfin : E.HasFiniteLeadingExponents)
    (hle : ∀ ν ∈ E.exponents, ∀ H ∈ P.openPositiveChamber, (ν H).re ≤ 0)
    (hne : (E.neutralExponents P.regularElement).Nonempty) :
    ∃ (d : ℕ) (H : P.splitPart), H ∈ P.openPositiveChamber ∧
      Set.InjOn (fun ν : P.ComplexDual => ν H) (E.neutralExponents P.regularElement) ∧
      ∃ (ν : E.neutralExponents P.regularElement) (a : A),
        (E.rayPolynomial ν.val a H).coeff d ≠ 0 ∧
        E.HasNeutralPolynomialBound Set.univ d (E.neutralExponents P.regularElement) := by
  classical
  let B := E.neutralExponents P.regularElement
  have hreg : P.regularElement ∈ P.openPositiveChamber := fun _ hα => hα.2
  have hB := (E.finite_neutralExponents_and_realPart_gap hfin hreg
    (fun ν hν => hle ν hν.1 P.regularElement hreg)).1
  let S := (Finset.range (E.degreeBound + 1)).filter fun k =>
    ∃ ν ∈ B, ∃ a : A, ∃ H ∈ P.openPositiveChamber, (E.rayPolynomial ν a H).coeff k ≠ 0
  have hmem {ν : P.ComplexDual} (hν : ν ∈ B) {a : A} {H : P.splitPart}
      (hH : H ∈ P.openPositiveChamber) {k : ℕ} (hk : (E.rayPolynomial ν a H).coeff k ≠ 0) : k ∈ S :=
    Finset.mem_filter.mpr ⟨Finset.mem_range.mpr (Nat.lt_succ_of_le
      ((le_natDegree_of_ne_zero hk).trans (E.natDegree_rayPolynomial_le _ _ _))), ν, hν, a, H, hH, hk⟩
  have hS : S.Nonempty := by
    obtain ⟨H, hH, _, _, ν, d, a, hc, _⟩ := E.exists_faceRayLeadingCoefficient hfin hle hne
    have hν : ν.val ∈ B := by
      change ν.val ∈ E.neutralExponents P.regularElement
      rw [← E.neutralExponents_eq_of_nonpos hle hH hreg]
      exact ν.property
    exact ⟨d, hmem hν hH hc⟩
  let d := S.max' hS
  obtain ⟨ν, hν, a, H', hH', hc⟩ := (Finset.mem_filter.mp (S.max'_mem hS)).2
  have hnonzero : MvPolynomial.homogeneousComponent d (E.polynomial ν a) ≠ 0 := by
    intro he
    exact hc (by rw [E.coeff_rayPolynomial, he, map_zero])
  obtain ⟨H, hH, hsep, hcoeff⟩ := exists_genericFaceRayDirection E hB ν a d hnonzero
  refine ⟨d, H, hH, hsep, ⟨ν, hν⟩, a, hcoeff, ?_⟩
  intro μ hμ b _
  refine ⟨((faceRayPolynomialDegree E hB μ b d).1).mpr ?_, fun h => (h hμ).elim⟩
  intro T hT _
  refine natDegree_le_iff_coeff_eq_zero.mpr fun k hk => ?_
  by_contra hn
  exact (not_le_of_gt hk) (S.le_max' k (hmem hμ hT hn))

/-- A standard face with a nonzero neutral term yields a nonzero highest
coefficient map. The map is linear in the Harish-Chandra source vector,
has the expected split and zero-Levi derivatives, and kills opposite
nilradical derivatives. Its values agree at any arguments giving equal
normalized ray values. -/
def FaceRayHighestCoefficientMapStatement (P₀ : ParabolicPair R) : Prop :=
  ∀ (hmin : P₀.IsMinimal) {H₀ : P₀.splitPart} (hH₀ : H₀ ∈ P₀.closedPositiveChamber),
    let P := P₀.chamberPointParabolic hmin H₀
    let h := P₀.chamberPointStandardFace hmin hH₀
    ∀ (π : HilbertRepresentation.{v, w} G), π.IsIrreducible → π.IsUnitary →
      IsAdmissibleLC π.action R.maximalCompact →
    let V := harishChandraSpace R π.toFrechet
    let f (x y : V) (g : G) := @inner ℂ π.Space _ x.val (π.action g y.val)
    ∀ (E : ∀ x y, CompatibleFaceExpansion h (f x y)) (x y₀ : V),
      ((E x y₀).face.neutralExponents P.regularElement).Nonempty →
      ∃ (H : P.splitPart), H ∈ P.openPositiveChamber ∧
        ∃ (ν : P.ComplexDual) (d : ℕ) (k₁ : R.maximalCompact) (L : V →ₗ[ℂ] FaceParameters P → ℂ),
          (∀ T : P.splitPart, (ν T).re = 0) ∧
          (∀ y a, L y a = ((E x y).face.rayPolynomial ν a H).coeff d) ∧
          (∃ y m, L y (k₁, m, 1) ≠ 0) ∧
          (∀ y b₁ b₂, Continuous (fun m => L y (b₁, m, b₂))) ∧
          (∀ y z a b, (∀ t, normalizedFaceValue (f x y) a H t = normalizedFaceValue (f x z) b H t) →
            L y a = L z b) ∧
          (∀ y b₁ m (X : P.zeroLevi.lieAlgebra),
            HasDerivAt (fun s : ℝ => L y (b₁, m * P.zeroLevi.exp (s • X), 1))
              (L (harishChandraRealDerivative R π.toFrechet
                (P.zeroLeviLieMap zeroLeviLieAlgebra X) y) (b₁, m, 1)) 0) ∧
          (∀ y b₁ m (X : P.splitPart),
            L (harishChandraRealDerivative R π.toFrechet (P.splitLieMap X) y) (b₁, m, 1) =
              (ν X - (P.rho X : ℂ)) * L y (b₁, m, 1)) ∧
          (∀ y b₁ m (X : R.lieAlgebra), (X : 𝔸) ∈ P.oppositeNilradical →
            L (harishChandraRealDerivative R π.toFrechet X y) (b₁, m, 1) = 0) ∧
          ∃ (S : Finset ℝ) (shift : ℝ → S → P.splitPart) (weight : ℝ → S → ℂ),
            ∀ y (a : FaceParameters P), Tendsto (fun t : ℝ =>
              ∑ j : S, weight t j * f x y
                ((a.1 : G) * ((P.splitPartExp (shift t j) : G) * (a.2.1 : G)) * (a.2.2 : G)))
              atTop (𝓝 (L y a))

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 2600000 in
theorem faceRayHighestCoefficientMap : FaceRayHighestCoefficientMapStatement.{u, v, w} P₀ := by
  intro hmin H₀ hH₀ P h π hirr hu ha V f E x y₀ hne
  let C := E x y₀
  obtain ⟨d, H, hH, hsep, ν, ⟨k₁, m₀, k₂⟩, hnonzero, hbound⟩ :=
    exists_neutralPolynomialBound_with_nonzero_top C.face C.faceFinite C.faceNonpos hne
  let B := C.face.neutralExponents P.regularElement
  have hreg : P.regularElement ∈ P.openPositiveChamber := fun _ hα => hα.2
  have hν (T : P.splitPart) : (ν.val T).re = 0 :=
    P.realPart_eq_zero_of_mem_openPositiveChamber (C.faceNonpos ν ν.property.1) hreg ν.property.2 T
  obtain ⟨L, hL, hCL, hEqL, hDeriv⟩ := faceRayMatrixCoefficientMap P₀ hmin hH₀ π hu ha x (E x)
    H hH (ν.val H) (hν H) d
  have hsingle (y : V) (hb : (E x y).face.HasNeutralPolynomialBound Set.univ d B) (a : FaceParameters P) :
      L y a = ((E x y).face.rayPolynomial ν.val a H).coeff d := by
    rw [hL]
    refine (E x y).neutralRayCoeff_eq_of_isolated hH (hν H) d a fun μ hμ hne hμν => ?_
    have hμB : μ ∉ B := fun hμB => hne (hsep hμB ν.property hμν)
    have hμreg : μ ∈ (E x y).face.neutralExponents P.regularElement :=
      (E x y).face.neutralExponents_eq_of_nonpos (E x y).faceNonpos hH hreg ▸ hμ
    rw [(E x y).face.coeff_rayPolynomial, (hb μ hμreg a (Set.mem_univ _)).2 hμB, map_zero]
  have hLy₀ : L y₀ (k₁, m₀, k₂) ≠ 0 :=
    fun he => hnonzero ((hsingle y₀ hbound _).symm.trans he)
  have hy₀ : y₀ ≠ 0 := by
    intro he
    apply hLy₀
    rw [he, map_zero]
    rfl
  have hglobal := faceRayGlobalPolynomialBound P₀ hmin hH₀ π hirr hu ha E x y₀ hy₀
    d B (C.finite_neutralExponents hreg) hbound
  have hLsingle (y : V) (a : FaceParameters P) := hsingle y (hglobal y) a
  let z₀ := harishChandraKAction R π.toFrechet k₂ y₀
  have he₀ : L z₀ (k₁, m₀, 1) = L y₀ (k₁, m₀, k₂) := by
    apply hEqL
    intro t
    simp only [normalizedFaceValue, Subgroup.coe_one, mul_one, map_mul]
    rfl
  refine ⟨H, hH, ν.val, d, k₁, L, hν, hLsingle, ⟨z₀, m₀, fun he => hLy₀ (he₀.symm.trans he)⟩,
    hCL, hEqL, hDeriv, ?_, ?_, ?_⟩
  · intro y b₁ m X
    rw [hLsingle, hLsingle]
    have hy := faceRaySplitBound hmin hH₀ π x (E x) d B y X
      (fun ξ hξ a _ => hglobal y ξ hξ a (Set.mem_univ _))
    exact hy.2 H hH ν.val (hν H) (b₁, m, 1) ⟨(b₁, m), rfl⟩
  · intro y b₁ m X hX
    let I := Set.range fun p : R.maximalCompact × P.zeroLeviSubgroup =>
      (p.1, p.2, (1 : R.maximalCompact))
    let C' := E x (harishChandraRealDerivative R π.toFrechet X y)
    have hn := (C'.hasNeutralPolynomialBound_iff_groupedRayBound I 0 Set.finite_empty).mp
      (faceRayOppositeNilradicalBound P₀ hmin hH₀ π hu ha E x y X hX)
    rw [hL]
    apply hn H hH (ν.val H) (hν H) d _ (b₁, m, 1) ⟨(b₁, m), rfl⟩
    rcases Nat.eq_zero_or_pos d with rfl | hd
    · simp
    · exact Or.inl hd
  · have hre (μ : P.ComplexDual) (hμ : μ ∈ B) : (μ H).re = 0 :=
      P.realPart_eq_zero_of_mem_openPositiveChamber (C.faceNonpos μ hμ.1) hreg hμ.2 H
    obtain ⟨S, w, hsample⟩ := faceRayTopFrequencySampling H hH (C.finite_neutralExponents hreg) hre hsep ν
    let shift (t : ℝ) (j : S) := (t + j.val) • H
    let weight (t : ℝ) (j : S) :=
      Complex.exp (-ν.val H * (t : ℂ)) * w j *
        (Complex.exp (↑(P.rho H * (t + j.val)) : ℂ) / (↑(t + j.val) : ℂ) ^ d)
    refine ⟨S, shift, weight, fun y a => ?_⟩
    let C' := E x y
    have hdeg := (C'.face.hasNeutralPolynomialBound_iff_separatedRays C'.faceNonpos Set.univ d B
      (C.finite_neutralExponents hreg)).mp (hglobal y) H hH hsep
    rw [hLsingle]
    apply (hsample C'.face (f x y) C'.isFaceExpansion C'.faceFinite
      (fun ξ hξ => C'.faceNonpos ξ hξ.1 H hH) a d
      (fun ξ hξ => (hdeg ξ hξ a (Set.mem_univ _)).1)
      (fun ξ hξ => (hdeg ξ hξ a (Set.mem_univ _)).2)).congr
    intro t
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [shift, weight, normalizedFaceValue, mul_assoc]
    ring

end Langlands.RealReductive.CoefficientExpansion
