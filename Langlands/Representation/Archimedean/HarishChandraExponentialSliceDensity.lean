import Langlands.Representation.Archimedean.HarishChandraExponentialSliceJacobian

/-! # Separation of the orbit and slice factors of the coordinate density -/

open Function Set
open scoped ContDiff Manifold

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Archimedean

open Langlands.Geometry.Manifold

private theorem det_block_lower {P Z : Type*} [AddCommGroup P] [Module ℝ P]
    [FiniteDimensional ℝ P] [AddCommGroup Z] [Module ℝ Z] [FiniteDimensional ℝ Z]
    (T : P × Z →ₗ[ℝ] P × Z) (A : P →ₗ[ℝ] P) (B : Z →ₗ[ℝ] Z)
    (hA : ∀ x, (T (x, 0)).1 = A x) (hB : ∀ y, T (0, y) = (0, B y)) :
    T.det = A.det * B.det := by
  classical
  let C := (LinearMap.snd ℝ P Z).comp (T.comp (LinearMap.inl ℝ P Z))
  let b := Module.finBasis ℝ P
  let c := Module.finBasis ℝ Z
  have hm : LinearMap.toMatrix (b.prod c) (b.prod c) T =
      Matrix.fromBlocks (LinearMap.toMatrix b b A) 0 (LinearMap.toMatrix b c C)
        (LinearMap.toMatrix c c B) := by
    ext (i | i) (j | j) <;> simp [LinearMap.toMatrix, hA, hB, C]
  rw [← LinearMap.det_toMatrix (b.prod c), hm, Matrix.det_fromBlocks_zero₁₂,
    LinearMap.det_toMatrix, LinearMap.det_toMatrix]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {G : Type*} [TopologicalSpace G] [Group G] [ChartedSpace H G] [LieGroup I ∞ G]

private theorem rightCoordinateDerivative_precompCLM
    {F₁ F₂ : Type*} [NormedAddCommGroup F₁] [NormedSpace ℝ F₁]
    [NormedAddCommGroup F₂] [NormedSpace ℝ F₂] {f : F₂ → G} (A : F₁ →L[ℝ] F₂) (p : F₁)
    (hf : MDifferentiableAt 𝓘(ℝ, F₂) I f (A p)) :
    rightCoordinateDerivative I (f ∘ A) p = (rightCoordinateDerivative I f (A p)).comp A := by
  let g (x : F₂) := f x * (f (A p))⁻¹
  have hg : MDifferentiableAt 𝓘(ℝ, F₂) I g (A p) :=
    (mdifferentiableAt_mul_right (I := I)).comp (A p) hf
  exact (hg.hasMFDerivAt.comp p A.hasFDerivAt.hasMFDerivAt).mfderiv

private theorem adjoint_mul_inv_conjugation (g h : G) (v : E) :
    groupTangentConjugation I g⁻¹ (groupTangentConjugation I (g * h * g⁻¹) v) =
      groupTangentConjugation I h (groupTangentConjugation I g⁻¹ v) := by
  have heq : g⁻¹ * (g * h * g⁻¹) = h * g⁻¹ := by group
  have hl := congrArg (fun A : E →L[ℝ] E => A v)
    (groupTangentConjugation_mul I g⁻¹ (g * h * g⁻¹))
  have hr := congrArg (fun A : E →L[ℝ] E => A v) (groupTangentConjugation_mul I h g⁻¹)
  exact hl.symm.trans ((congrArg (fun x => groupTangentConjugation I x v) heq).trans hr)

private theorem rightCoordinateDerivative_conjugation_translated
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] {f k : F → G} {p : F}
    (hf : MDifferentiableAt 𝓘(ℝ, F) I f p) (hk : MDifferentiableAt 𝓘(ℝ, F) I k p) :
    let K : E →L[ℝ] E := groupTangentConjugation I (k p)⁻¹
    let B : E →L[ℝ] E := groupTangentConjugation I (f p)
    K.comp (rightCoordinateDerivative I (fun q => k q * f q * (k q)⁻¹) p) =
      (1 - B).comp (K.comp (rightCoordinateDerivative I k p)) + rightCoordinateDerivative I f p := by
  intro K B
  let C : E →L[ℝ] E := groupTangentConjugation I (k p * f p * (k p)⁻¹)
  let A : E →L[ℝ] E := groupTangentConjugation I (k p)
  have h : rightCoordinateDerivative I (fun q => k q * f q * (k q)⁻¹) p =
      (1 - C).comp (rightCoordinateDerivative I k p) + A.comp (rightCoordinateDerivative I f p) :=
    rightCoordinateDerivative_conjugation_family I hf hk
  rw [h]
  apply ContinuousLinearMap.ext
  intro v
  let w := rightCoordinateDerivative I k p v
  let u := rightCoordinateDerivative I f p v
  have hKC : K (C w) = B (K w) := adjoint_mul_inv_conjugation I (k p) (f p) w
  have hKA : K (A u) = u := groupTangentConjugation_inv_apply I (k p) u
  change K (w - C w + A u) = K w - B (K w) + u
  rw [map_add, map_sub, hKC, hKA]

variable [I.Boundaryless] [T2Space G] [FiniteDimensional ℝ E]

private local instance : CompleteSpace E := FiniteDimensional.complete ℝ E
private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

local notation "Orbit(" a ")" => LinearMap.range (conjugationDifference I a)
private abbrev fixedLieModule (a : G) : Submodule ℝ E := (realAdjointFixedSubalgebra I a).toSubmodule
local notation "Fixed(" a ")" => fixedLieModule I a
local notation "Params(" a ")" => Orbit(a) × Fixed(a)

private def orbitExponential (a : G) (x : Orbit(a)) : G :=
  boundarylessExponential I (x : E)

private theorem contMDiff_orbitExponential (a : G) :
    ContMDiff 𝓘(ℝ, Orbit(a)) I ∞ (orbitExponential I a) :=
  (contMDiff_boundarylessExponential (G := G) I).comp (Orbit(a)).subtypeL.contDiff.contMDiff

private theorem contMDiff_translatedCentralizerExponential (a : G) :
    ContMDiff 𝓘(ℝ, Fixed(a)) I ∞ (fun Y : Fixed(a) => translatedCentralizerExponential I a Y) :=
  contMDiff_const.mul
    ((contMDiff_boundarylessExponential (G := G) I).comp (Fixed(a)).subtypeL.contDiff.contMDiff)

private theorem rightSliceDerivative_translated (a : G) (x : Orbit(a)) (Y : Fixed(a))
    (w : Params(a)) :
    let K : E →L[ℝ] E := groupTangentConjugation I (orbitExponential I a x)⁻¹
    let B : E →L[ℝ] E := groupTangentConjugation I (translatedCentralizerExponential I a Y)
    K (rightCoordinateDerivative I (fixedExponentialConjugationSlice I a) (x, Y) w) =
      (1 - B) (K (rightCoordinateDerivative I (orbitExponential I a) x w.1)) +
        rightCoordinateDerivative I (fun y : Fixed(a) => translatedCentralizerExponential I a y) Y w.2 := by
  intro K B
  let F₁ := ContinuousLinearMap.fst ℝ Orbit(a) Fixed(a)
  let F₂ := ContinuousLinearMap.snd ℝ Orbit(a) Fixed(a)
  let k := orbitExponential I a ∘ F₁
  let b := (fun y : Fixed(a) => translatedCentralizerExponential I a y) ∘ F₂
  let p : Params(a) := (x, Y)
  have hk := (contMDiff_orbitExponential I a).mdifferentiable (by simp) x
  have hb := (contMDiff_translatedCentralizerExponential I a).mdifferentiable (by simp) Y
  have hk' : MDifferentiableAt 𝓘(ℝ, Params(a)) I k p := hk.comp p F₁.differentiableAt.mdifferentiableAt
  have hb' : MDifferentiableAt 𝓘(ℝ, Params(a)) I b p := hb.comp p F₂.differentiableAt.mdifferentiableAt
  have h := rightCoordinateDerivative_conjugation_translated I hb' hk'
  change K.comp (rightCoordinateDerivative I (fixedExponentialConjugationSlice I a) p) =
    (1 - B).comp (K.comp (rightCoordinateDerivative I k p)) + rightCoordinateDerivative I b p at h
  rw [rightCoordinateDerivative_precompCLM I F₁ p hk, rightCoordinateDerivative_precompCLM I F₂ p hb] at h
  exact congrArg (fun D : Params(a) →L[ℝ] E => D w) h

private theorem rightTranslatedCentralizerExponentialDerivative (a : G) (Y v : Fixed(a)) :
    rightCoordinateDerivative I (fun y : Fixed(a) => translatedCentralizerExponential I a y) Y v =
      (fixedExponentialDerivative I a Y v : E) := by
  have h := rightSliceDerivative_translated I a 0 Y (0, v)
  dsimp only at h
  have h₀ : orbitExponential I a 0 = 1 := by simp [orbitExponential]
  rw [h₀, inv_one, groupTangentConjugation_one,
    rightCoordinateDerivative_fixedExponentialConjugationSlice_zero_fst] at h
  simpa only [map_zero, zero_add, ContinuousLinearMap.id_apply, Submodule.coe_zero] using h.symm

/-- The orbit coordinate derivative transported back by the inverse of the orbit
    conjugation, then projected onto the transverse range. -/
def exponentialOrbitCoordinateDerivative (a : G)
    (ha : IsCompl Orbit(a) (LinearMap.ker (conjugationDifference I a))) (x : Orbit(a)) :
    Orbit(a) →L[ℝ] Orbit(a) :=
  let L := fixedExponentialSliceBlockEquiv I a ha
  let K : E →L[ℝ] E := groupTangentConjugation I (orbitExponential I a x)⁻¹
  (ContinuousLinearMap.fst ℝ Orbit(a) Fixed(a)).comp
    (L.symm.toContinuousLinearMap.comp (K.comp (rightCoordinateDerivative I (orbitExponential I a) x)))

set_option maxHeartbeats 1000000 in
private theorem fixedExponentialSliceDensity_blocks
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (hclass : IsHarishChandraClass (G := G) I) (a : G)
    (ha : IsCompl Orbit(a) (LinearMap.ker (conjugationDifference I a))) (x : Orbit(a)) (Y : Fixed(a)) :
    fixedExponentialSliceDensity I a (fixedExponentialSliceBlockEquiv I a ha) (x, Y) =
      |(exponentialOrbitCoordinateDerivative I a ha x).det| *
        fixedExponentialSliceDensity I a (fixedExponentialSliceBlockEquiv I a ha) (0, Y) := by
  let L := fixedExponentialSliceBlockEquiv I a ha
  let K : E →L[ℝ] E := groupTangentConjugation I (orbitExponential I a x)⁻¹
  let B : E →L[ℝ] E := groupTangentConjugation I (translatedCentralizerExponential I a Y)
  let D := rightCoordinateDerivative I (fixedExponentialConjugationSlice I a) (x, Y)
  let N := K.comp (rightCoordinateDerivative I (orbitExponential I a) x)
  let T := L.symm.toContinuousLinearMap.comp (K.comp D)
  let J := exponentialOrbitCoordinateDerivative I a ha x
  let O := exponentialSliceOrbitDerivative I a Y
  let V := fixedExponentialDerivative I a Y
  have hT (w : Params(a)) : L (T w) = (1 - B) (N w.1) + (V w.2 : E) := by
    have h := rightSliceDerivative_translated I a x Y w
    rw [rightTranslatedCentralizerExponentialDerivative I a Y] at h
    change K (D w) = (1 - B) (N w.1) + (V w.2 : E) at h
    change L (L.symm (K (D w))) = _
    rwa [L.apply_symm_apply]
  have hB (v : Fixed(a)) : B (v : E) ∈ Fixed(a) := by
    let A : E →L[ℝ] E := groupTangentConjugation I a
    have hAB : A.comp B = B.comp A := by
      rw [← groupTangentConjugation_mul, ← groupTangentConjugation_mul,
        (commute_translatedCentralizerExponential I a Y).eq]
    have hv : A (v : E) = (v : E) := sub_eq_zero.mp (LinearMap.mem_ker.mp v.property)
    change A (B (v : E)) - B (v : E) = 0
    have he := congrArg (fun T : E →L[ℝ] E => T (v : E)) hAB
    change A (B (v : E)) = B (A (v : E)) at he
    rw [he, hv, sub_self]
  have hX (u : Orbit(a)) : (T (u, 0)).1 = O (J u) := by
    let v := L.symm (N u)
    let d : Fixed(a) := ⟨(1 - B) (v.2 : E), (Fixed(a)).sub_mem v.2.property (hB v.2)⟩
    have hsplit : N u = (v.1 : E) + (v.2 : E) := (L.apply_symm_apply (N u)).symm
    have h : T (u, 0) = (O (J u), d) := by
      apply L.injective
      rw [hT, hsplit, map_add]
      change (1 - B) (v.1 : E) + (1 - B) (v.2 : E) + (V 0 : E) =
        ((O (J u) : Orbit(a)) : E) + (d : E)
      simp only [map_zero, Submodule.coe_zero, add_zero]
      rfl
    exact congrArg Prod.fst h
  have hY (v : Fixed(a)) : T (0, v) = (0, V v) := by
    apply L.injective
    rw [hT]
    change (1 - B) (N 0) + (V v : E) = ((0 : Orbit(a)) : E) + (V v : E)
    simp
  have hdet : T.det = O.det * J.det * V.det := by
    have h := det_block_lower T.toLinearMap (O.comp J).toLinearMap V.toLinearMap hX hY
    exact h.trans (congrArg (fun d : ℝ => d * V.det)
      (LinearMap.det_comp O.toLinearMap J.toLinearMap))
  let C := L.symm.toContinuousLinearMap.comp (K.comp L.toContinuousLinearMap)
  let D₀ := L.symm.toContinuousLinearMap.comp D
  have hC : T = C.comp D₀ := by
    apply ContinuousLinearMap.ext
    intro p
    change L.symm (K (D p)) = L.symm (K (L (L.symm (D p))))
    rw [L.apply_symm_apply]
  have hCdet : C.det = K.det := LinearMap.det_conj K.toLinearMap L.symm.toLinearEquiv
  have hK : |K.det| = 1 := absDet_groupTangentConjugation_eq_one_of_harishChandraClass I hclass _
  have hAbs : |T.det| = |D₀.det| := by
    rw [hC, show (C.comp D₀).det = C.det * D₀.det from LinearMap.det_comp _ _,
      abs_mul, hCdet, hK, one_mul]
  change |D₀.det| = |J.det| * _
  rw [← hAbs, hdet, abs_mul, abs_mul, fixedExponentialSliceDensity_zero_fst]
  change |O.det| * |J.det| * |V.det| = |J.det| * (|O.det| * |V.det|)
  ring

private theorem fixedExponentialSliceDensity_normalization (a : G) (L L₀ : Params(a) ≃L[ℝ] E)
    (p : Params(a)) :
    fixedExponentialSliceDensity I a L p =
      |(L.symm.toContinuousLinearMap.comp L₀.toContinuousLinearMap).det| *
        fixedExponentialSliceDensity I a L₀ p := by
  let D := rightCoordinateDerivative I (fixedExponentialConjugationSlice I a) p
  let C := L.symm.toContinuousLinearMap.comp L₀.toContinuousLinearMap
  let D₀ := L₀.symm.toContinuousLinearMap.comp D
  have h : L.symm.toContinuousLinearMap.comp D = C.comp D₀ := by
    apply ContinuousLinearMap.ext
    intro w
    change L.symm (D w) = L.symm (L₀ (L₀.symm (D w)))
    rw [L₀.apply_symm_apply]
  change |(L.symm.toContinuousLinearMap.comp D).det| = |C.det| * |D₀.det|
  rw [h, show (C.comp D₀).det = C.det * D₀.det from LinearMap.det_comp _ _, abs_mul]

/-- The chart density separates into an orbit-coordinate factor and the
    density at the translated exponential slice. -/
theorem fixedExponentialSliceDensity_factor
    [SecondCountableTopology G] [MeasurableSpace G] [BorelSpace G]
    (hclass : IsHarishChandraClass (G := G) I) (a : G)
    (ha : IsCompl Orbit(a) (LinearMap.ker (conjugationDifference I a)))
    (L : Params(a) ≃L[ℝ] E) (x : Orbit(a)) (Y : Fixed(a)) :
    fixedExponentialSliceDensity I a L (x, Y) =
      |(exponentialOrbitCoordinateDerivative I a ha x).det| * fixedExponentialSliceDensity I a L (0, Y) := by
  let L₀ := fixedExponentialSliceBlockEquiv I a ha
  rw [fixedExponentialSliceDensity_normalization I a L L₀ (x, Y),
    fixedExponentialSliceDensity_normalization I a L L₀ (0, Y),
    fixedExponentialSliceDensity_blocks I hclass a ha x Y]
  ring

end Langlands.Archimedean
