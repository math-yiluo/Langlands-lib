import Langlands.Analysis.ShiftedExponentialPolynomialRecovery
import Langlands.Representation.RealReductive.ChamberExpansionDifferentiability
import Langlands.Representation.RealReductive.FaceRayCompactUniformSampling
import Langlands.Representation.RealReductive.FaceRayDirection
import Langlands.Representation.RealReductive.TemperedCommonFaceData

/-! # Common samples for a finite family of face expansions -/

noncomputable section

open Filter Polynomial
open scoped Classical InnerProductSpace

set_option autoImplicit false

namespace Langlands.RealReductive.CoefficientExpansion

universe u v w i

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P₀ P : ParabolicPair R}

/-- The sum of the coefficients at a frequency after restriction to a face ray. -/
def groupedRayCoeff {X : Type i} (E : CoefficientExpansion P X) (H : P.splitPart)
    {B : Set P.ComplexDual} [Fintype B] (ζ : ℂ) (k : ℕ) (a : X) : ℂ :=
  ∑ ν : B, if ν.val H = ζ then (E.rayPolynomial ν.val a H).coeff k else 0

theorem groupedRayCoeff_eq_of_isolated {X : Type i} (E : CoefficientExpansion P X)
    (H : P.splitPart) {B : Set P.ComplexDual} [Fintype B] (ν : B) (k : ℕ) (a : X)
    (hzero : ∀ μ : B, μ ≠ ν → μ.val H = ν.val H → (E.rayPolynomial μ.val a H).coeff k = 0) :
    E.groupedRayCoeff H (B := B) (ν.val H) k a = (E.rayPolynomial ν.val a H).coeff k := by
  unfold groupedRayCoeff
  rw [Finset.sum_eq_single ν]
  · rw [ite_eq_left rfl]
  · intro μ _ hμ
    by_cases h : μ.val H = ν.val H
    · rw [ite_eq_left h, hzero μ hμ h]
    · rw [ite_eq_right h]
  · simp

theorem CompatibleFaceExpansion.finite_neutralExponents {h : P₀.StandardFace P} {f : G → ℂ}
    (C : CompatibleFaceExpansion h f) {H : P.splitPart} (hH : H ∈ P.openPositiveChamber) :
    (C.face.neutralExponents H).Finite :=
  (C.face.finite_neutralExponents_and_realPart_gap C.faceFinite hH
    (fun ν hν => C.faceNonpos ν hν.1 H hH)).1

/-- The polynomial coefficient at a given degree and ray frequency,
summed over the neutral exponents with that frequency. -/
def CompatibleFaceExpansion.neutralRayCoeff {h : P₀.StandardFace P} {f : G → ℂ}
    (C : CompatibleFaceExpansion h f) {H : P.splitPart} (hH : H ∈ P.openPositiveChamber)
    (ζ : ℂ) (k : ℕ) (a : R.maximalCompact × P.zeroLeviSubgroup × R.maximalCompact) : ℂ :=
  ∑ ν ∈ (C.finite_neutralExponents hH).toFinset,
    if ν H = ζ then (C.face.rayPolynomial ν a H).coeff k else 0

theorem CompatibleFaceExpansion.neutralRayCoeff_eq_grouped {h : P₀.StandardFace P} {f : G → ℂ}
    (C : CompatibleFaceExpansion h f) {H : P.splitPart} (hH : H ∈ P.openPositiveChamber)
    {B : Set P.ComplexDual} [Fintype B] (hre : ∀ ν ∈ B, (ν H).re = 0)
    (hB : C.face.neutralExponents H ⊆ B)
    (ζ : ℂ) (k : ℕ) (a : R.maximalCompact × P.zeroLeviSubgroup × R.maximalCompact) :
    C.neutralRayCoeff hH ζ k a = C.face.groupedRayCoeff H (B := B) ζ k a := by
  unfold neutralRayCoeff groupedRayCoeff
  rw [← Finset.sum_subtype B.toFinset (fun _ => Set.mem_toFinset)
    (fun ν => if ν H = ζ then (C.face.rayPolynomial ν a H).coeff k else 0)]
  refine Finset.sum_subset (fun ν hν => Set.mem_toFinset.mpr
    (hB ((C.finite_neutralExponents hH).mem_toFinset.mp hν))) ?_
  intro ν hνB hν
  have hnot : ν ∉ C.face.exponents := fun hmem =>
    hν ((C.finite_neutralExponents hH).mem_toFinset.mpr ⟨hmem, hre ν (Set.mem_toFinset.mp hνB)⟩)
  simp [C.face.rayPolynomial_eq_zero_of_notMem_exponents hnot]

theorem CompatibleFaceExpansion.neutralRayCoeff_eq_of_isolated {h : P₀.StandardFace P} {f : G → ℂ}
    (C : CompatibleFaceExpansion h f) {H : P.splitPart} (hH : H ∈ P.openPositiveChamber)
    {ν : P.ComplexDual} (hre : (ν H).re = 0) (k : ℕ)
    (a : R.maximalCompact × P.zeroLeviSubgroup × R.maximalCompact)
    (hzero : ∀ μ ∈ C.face.neutralExponents H, μ ≠ ν → μ H = ν H →
      (C.face.rayPolynomial μ a H).coeff k = 0) :
    C.neutralRayCoeff hH (ν H) k a = (C.face.rayPolynomial ν a H).coeff k := by
  let B := insert ν (C.face.neutralExponents H)
  let _ := ((C.finite_neutralExponents hH).insert ν).fintype
  have hB : C.face.neutralExponents H ⊆ B := Set.subset_insert _ _
  have hBRe (μ : P.ComplexDual) (hμ : μ ∈ B) : (μ H).re = 0 := by
    rcases Set.mem_insert_iff.mp hμ with rfl | hμ
    · exact hre
    · exact hμ.2
  rw [C.neutralRayCoeff_eq_grouped hH hBRe hB]
  refine C.face.groupedRayCoeff_eq_of_isolated H (⟨ν, Set.mem_insert _ _⟩ : B) k a ?_
  intro μ hμ he
  have hne : μ.val ≠ ν := fun h => hμ (Subtype.ext h)
  exact hzero μ.val ((Set.mem_insert_iff.mp μ.property).resolve_left hne) hne he

/-- For a finite family of unitary matrix coefficients with compatible face
expansions, common samples recover the grouped neutral ray coefficients
uniformly on compact subsets of the zero Levi. -/
def FaceRayFamilySamplingStatement (P₀ : ParabolicPair R) : Prop :=
  ∀ (hmin : P₀.IsMinimal) {H₀ : P₀.splitPart} (hH₀ : H₀ ∈ P₀.closedPositiveChamber),
    let P := P₀.chamberPointParabolic hmin H₀
    let h := P₀.chamberPointStandardFace hmin hH₀
    ∀ (π : HilbertRepresentation.{v, w} G), π.IsUnitary → IsAdmissibleLC π.action R.maximalCompact →
    ∀ {ι : Type i} [Finite ι] (x : ι → π.Space) (y : ι → harishChandraSpace R π.toFrechet),
      let f (j : ι) (g : G) := ⟪x j, π.action g (y j).val⟫_ℂ
      (∀ j, IsKBifiniteFunction R (f j)) →
      ∀ (E : ∀ j, CompatibleFaceExpansion h (f j))
        (H : P.splitPart), H ∈ P.openPositiveChamber →
        ∀ {B : Set P.ComplexDual} [Fintype B], (∀ ν ∈ B, (ν H).re = 0) →
          (∀ j, (E j).face.neutralExponents H ⊆ B) →
          ∀ (ζ : ℂ), ζ.re = 0 → ∀ (k : ℕ), ∃ (S : Finset ℝ) (w : ℝ → S → ℂ),
            ∀ j (k₁ k₂ : R.maximalCompact) (K : Set P.zeroLeviSubgroup), IsCompact K →
              TendstoUniformlyOn
                (fun t m => ∑ s : S, w t s * normalizedFaceValue (f j) (k₁, m, k₂) H (t + s.val))
                (fun m => (E j).face.groupedRayCoeff H (B := B) ζ k (k₁, m, k₂)) atTop K

set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1000000 in
theorem faceRayFamilySampling : FaceRayFamilySamplingStatement.{u, v, w, i} P₀ := by
  classical
  intro hmin H₀ hH₀ P h π hu ha ι _ x y f hK E H hH B _ him hsub ζ hζ k
  let _ := Fintype.ofFinite ι
  let d := Finset.univ.sup fun j : ι => (E j).face.degreeBound
  have hdeg (j : ι) (a) (μ : B) : ((E j).face.rayPolynomial μ.val a H).natDegree ≤ d :=
    ((E j).face.natDegree_rayPolynomial_le μ.val a H).trans
      (Finset.le_sup (f := fun j : ι => (E j).face.degreeBound) (Finset.mem_univ j))
  obtain ⟨S, w, D, hD, hw, hrec⟩ :=
    Langlands.Analysis.shiftedExponentialPolynomialRecovery_fiber
      (fun μ : B => μ.val H) d (fun μ => him μ μ.property) ζ hζ k
  refine ⟨S, w, ?_⟩
  intro j k₁ k₂ K hKc
  obtain ⟨_, δ, hδ, hgap⟩ := (E j).face.finite_neutralExponents_and_realPart_gap
    (E j).faceFinite hH (fun μ hμ => (E j).faceNonpos μ hμ.1 H hH)
  have hgap' (μ : P.ComplexDual) (hμ : μ ∈ (E j).face.exponents) (hμB : μ ∉ B) :
      (μ H).re ≤ -δ :=
    (hgap μ hμ).resolve_left fun hμ' => hμB (hsub j hμ')
  have hImChamber (U : P₀.splitPart) :
      ∃ C : ℝ, 0 ≤ C ∧ ∀ μ ∈ (E j).chamber.exponents, |(μ U).im| ≤ C :=
    exists_imaginaryBound_of_restrictExponents (E' := (E j).chamber) (E j).chamberFinite
      LinearMap.id (fun μ hμ => ⟨μ, hμ, fun _ => rfl⟩) U
  exact faceRayCompactUniformSampling P₀ hmin hH₀ π hu ha (x j) (y j) (hK j) (E j).chamber
    (E j).face (E j).isChamberExpansion (E j).isRegrouping (E j).isFaceExpansion hImChamber
    H hH δ hδ hgap' d (hdeg j) (fun q => ∑ μ : B, if μ.val H = ζ then (q μ).coeff k else 0)
    S w D hD hw hrec k₁ k₂ K hKc

end Langlands.RealReductive.CoefficientExpansion
