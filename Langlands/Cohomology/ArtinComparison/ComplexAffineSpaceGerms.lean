import Langlands.Cohomology.ArtinComparison.ComplexHolomorphicGerms
import Langlands.Cohomology.ArtinComparison.EtaleCoordinateValues
import Langlands.AlgebraicGeometry.PointManifold.Analytic.RegularC2Families

/-! # Holomorphic germs on complex affine space -/

noncomputable section

open AlgebraicGeometry CategoryTheory Filter Opposite Topology TopologicalSpace
open Langlands.AlgebraicGeometry.PointTopology
open Langlands.AlgebraicGeometry.PointManifold (localValue_of_mem localValue_ne_zero
  localValue_pow localValue_top_eq)
open Langlands.AlgebraicGeometry.PointManifold.Analytic (regularEvaluation)

namespace Langlands.Cohomology.ArtinComparison

/-- Affine space over `ℂ`, presented by its polynomial coordinate ring. -/
def complexAffineSpace (n : ℕ) : Over (Spec (.of ℂ)) :=
  ringTest ℂ (MvPolynomial (Fin n) ℂ)

instance (n : ℕ) : IsAffine (complexAffineSpace n).left :=
  inferInstanceAs (IsAffine (Spec (.of (MvPolynomial (Fin n) ℂ))))

instance (n : ℕ) : LocallyOfFiniteType (complexAffineSpace n).hom :=
  HasRingHomProperty.Spec_iff.mpr (RingHom.finiteType_algebraMap.mpr inferInstance)

/-- Polynomial coordinates identify the complex points of affine space with `ℂⁿ`. -/
def complexAffineSpacePointEquiv (n : ℕ) : (Fin n → ℂ) ≃ₜ complexPoints (complexAffineSpace n) where
  toEquiv := (polynomialPointEquiv n).toEquiv
  continuous_toFun := by
    change Continuous[_, schemePointTopology ℂ (complexAffineSpace n) ℂ] (polynomialPointEquiv n)
    rw [schemePointTopology_eq_affine]
    exact (polynomialPointEquiv n).continuous
  continuous_invFun := by
    change Continuous[schemePointTopology ℂ (complexAffineSpace n) ℂ, _]
      (polynomialPointEquiv n).symm
    rw [schemePointTopology_eq_affine]
    exact (polynomialPointEquiv n).symm.continuous

variable {n : ℕ}

/-- Global sections on complex affine space are polynomials. -/
abbrev complexAffineSpaceCoordinates (n : ℕ) :
    AffineCoordinateRing ℂ (complexAffineSpace n) ≃ₐ[ℂ] MvPolynomial (Fin n) ℂ :=
  spectrumCoordinateAlgEquiv ℂ (MvPolynomial (Fin n) ℂ)

/-- Evaluating a global section at a complex point evaluates its polynomial in the coordinates. -/
theorem complexLocalValue_complexAffineSpace_top (z : Fin n → ℂ)
    (s : Γ((complexAffineSpace n).left, ⊤)) :
    complexLocalValue (complexAffineSpace n) ⊤ s (complexAffineSpacePointEquiv n z) =
      MvPolynomial.aeval z (complexAffineSpaceCoordinates n s) := by
  unfold complexLocalValue
  rw [localValue_top_eq]
  erw [Equiv.apply_symm_apply]
  let a : AffineCoordinateRing ℂ (complexAffineSpace n) := s
  let P := complexAffineSpaceCoordinates n a
  calc
    regularEvaluation (polynomialPointEquiv n z) a =
        regularEvaluation (polynomialPointEquiv n z) ((complexAffineSpaceCoordinates n).symm P) :=
      congrArg (regularEvaluation (polynomialPointEquiv n z))
        ((complexAffineSpaceCoordinates n).symm_apply_apply a).symm
    _ = MvPolynomial.aeval z P := regularEvaluation_polynomialPointEquiv n z P

private theorem complexLocalValue_top_pow {Y : Over (Spec (.of ℂ))}
    (d : Γ(Y.left, ⊤)) (k : ℕ) (y : complexPoints Y) :
    complexLocalValue Y ⊤ (d ^ k) y = complexLocalValue Y ⊤ d y ^ k :=
  localValue_pow (X := Y) ⊤ d k (p := (rationalPointEquiv ℂ Y).symm y) (Opens.mem_top _)

/-- A regular section on a Zariski open is locally the ratio of two polynomial evaluations
in the affine coordinates. -/
theorem complexLocalValue_complexAffineSpace_eventuallyEq_div
    {U : (complexAffineSpace n).left.Opens} (s : Γ((complexAffineSpace n).left, U))
    {z : Fin n → ℂ} (hz : complexAffineSpacePointEquiv n z ∈ complexZariskiOpen _ U) :
    ∃ P Q : MvPolynomial (Fin n) ℂ, MvPolynomial.aeval z Q ≠ 0 ∧
      ∀ᶠ w in 𝓝 z, complexLocalValue (complexAffineSpace n) U s
        (complexAffineSpacePointEquiv n w) = MvPolynomial.aeval w P / MvPolynomial.aeval w Q := by
  let X := complexAffineSpace n
  let x := complexAffineSpacePointEquiv n z
  let p := (rationalPointEquiv ℂ X).symm x
  have hp : p.left (IsLocalRing.closedPoint ℂ) ∈ U := hz
  obtain ⟨_, ⟨_, ⟨d, rfl⟩, rfl⟩, hpd, hsub⟩ :=
    (isBasis_basicOpen X.left).exists_subset_of_mem_open hp U.isOpen
  let D := X.left.basicOpen d
  have hVU : D ≤ U := hsub
  let sD : Γ(X.left, D) := X.left.presheaf.map (homOfLE hVU).op s
  obtain ⟨k, a, ha⟩ := IsLocalization.Away.surj (S := Γ(X.left, X.left.basicOpen d)) d sD
  have ha' : sD * X.left.presheaf.map (homOfLE (show D ≤ ⊤ from le_top)).op (d ^ k) =
      X.left.presheaf.map (homOfLE (show D ≤ ⊤ from le_top)).op a := by
    rw [map_pow]
    exact ha
  refine ⟨complexAffineSpaceCoordinates n a, complexAffineSpaceCoordinates n (d ^ k), ?_, ?_⟩
  · rw [← complexLocalValue_complexAffineSpace_top, complexLocalValue_top_pow]
    exact pow_ne_zero _ (localValue_ne_zero d hpd)
  have hD : x ∈ complexZariskiOpen X D := hpd
  have he := (complexAffineSpacePointEquiv n).continuous.continuousAt.eventually_mem
    ((complexZariskiOpen X D).isOpen.mem_nhds hD)
  filter_upwards [he] with w hw
  rw [← complexLocalValue_complexAffineSpace_top, ← complexLocalValue_complexAffineSpace_top]
  have hne : complexLocalValue X ⊤ (d ^ k) (complexAffineSpacePointEquiv n w) ≠ 0 := by
    rw [complexLocalValue_top_pow]
    exact pow_ne_zero _ (localValue_ne_zero d hw)
  apply (eq_div_iff hne).mpr
  rw [← complexLocalValue_res hVU s hw, ← complexLocalValue_res le_top (d ^ k) hw,
    ← complexLocalValue_res le_top a hw]
  let pw := (rationalPointEquiv ℂ X).symm (complexAffineSpacePointEquiv n w)
  have hpw : pw.left (IsLocalRing.closedPoint ℂ) ∈ D := hw
  let ev : Γ(X.left, D) →+* ℂ := (Langlands.AlgebraicGeometry.Picard.pointEval X pw).comp
    (X.left.presheaf.germ D _ hpw).hom
  have hev (b : Γ(X.left, D)) :
      complexLocalValue X D b (complexAffineSpacePointEquiv n w) = ev b :=
    localValue_of_mem b hpw
  simp only [hev, ← map_mul]
  exact congrArg ev ha'

/-- Polynomial evaluations are analytic in the affine coordinates. -/
theorem analyticAt_aeval_complex {P : MvPolynomial (Fin n) ℂ} {z : Fin n → ℂ} :
    AnalyticAt ℂ (fun w : Fin n → ℂ => MvPolynomial.aeval w P) z :=
  AnalyticAt.aeval_mvPolynomial
    (fun i => (ContinuousLinearMap.proj (R := ℂ) (φ := fun _ : Fin n => ℂ) i).analyticAt z) P

/-- The value of a regular section is analytic on its domain in affine coordinates. -/
theorem complexLocalValue_complexAffineSpace_analyticAt
    {U : (complexAffineSpace n).left.Opens} (s : Γ((complexAffineSpace n).left, U))
    {z : Fin n → ℂ} (hz : complexAffineSpacePointEquiv n z ∈ complexZariskiOpen _ U) :
    AnalyticAt ℂ (complexLocalValue (complexAffineSpace n) U s ∘ complexAffineSpacePointEquiv n)
      z := by
  obtain ⟨P, Q, hQ, hPQ⟩ := complexLocalValue_complexAffineSpace_eventuallyEq_div s hz
  change (complexLocalValue (complexAffineSpace n) U s ∘ complexAffineSpacePointEquiv n) =ᶠ[𝓝 z]
    (fun w => MvPolynomial.aeval w P / MvPolynomial.aeval w Q) at hPQ
  exact (analyticAt_aeval_complex (P := P)).div (analyticAt_aeval_complex (P := Q)) hQ
    |>.congr hPQ.symm

/-- On complex affine space, `IsComplexAnalyticAt` is analyticity in the polynomial coordinates. -/
theorem isComplexAnalyticAt_complexAffineSpace_iff
    {f : complexPoints (complexAffineSpace n) → ℂ} {z : Fin n → ℂ} :
    IsComplexAnalyticAt f (complexAffineSpacePointEquiv n z) ↔
      AnalyticAt ℂ (f ∘ complexAffineSpacePointEquiv n) z := by
  let e := complexAffineSpacePointEquiv n
  constructor
  · rintro ⟨U, hz, m, a, F, hF, hf⟩
    change f =ᶠ[𝓝 (e z)] (fun w => F (fun i => complexLocalValue (complexAffineSpace n) U (a i) w))
      at hf
    have hcoords : AnalyticAt ℂ (fun w : Fin n → ℂ =>
        fun i => complexLocalValue (complexAffineSpace n) U (a i) (e w)) z := by
      rw [analyticAt_pi_iff]
      exact fun i => complexLocalValue_complexAffineSpace_analyticAt (a i) hz
    exact (hF.comp hcoords).congr
      (hf.comp_tendsto e.continuous.continuousAt).symm
  · intro hf
    let c : Fin n → Γ((complexAffineSpace n).left, ⊤) :=
      fun i => (complexAffineSpaceCoordinates n).symm (MvPolynomial.X i)
    have hc (w : complexPoints (complexAffineSpace n)) :
        (fun i => complexLocalValue (complexAffineSpace n) ⊤ (c i) w) = e.symm w := by
      obtain ⟨v, rfl⟩ := e.surjective w
      funext i
      rw [complexLocalValue_complexAffineSpace_top, e.symm_apply_apply]
      simp [c]
    refine ⟨⊤, trivial, n, c, f ∘ e, ?_, ?_⟩
    · rwa [hc, e.symm_apply_apply]
    · exact Eventually.of_forall fun w => by rw [hc, Function.comp_apply, e.apply_symm_apply]

end Langlands.Cohomology.ArtinComparison
