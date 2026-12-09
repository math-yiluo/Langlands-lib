import Langlands.Representation.NormalizedIntertwining.Archimedean.IdentityPresentation
import Langlands.Representation.NormalizedIntertwining.Archimedean.NormalizePresentation
import Langlands.Representation.NormalizedIntertwining.Archimedean.CocycleChamber
import Langlands.LocalFactor.ArchimedeanPresentation

/-! # Normalizing meromorphic presentations and comparing regular values -/

open Set MeasureTheory

namespace Langlands.NormalizedIntertwining.Archimedean

open GeneralLinear Langlands.Archimedean Langlands.HarmonicAnalysis
open LocalFactor.Archimedean

set_option backward.isDefEq.respectTransparency false

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N} {π : Blocks F B}
  {σ τ : Equiv.Perm (Fin B.length)}

/-- Reordering the coordinates preserves openness and density of a parameter set. -/
theorem open_dense_preimage_permutedParameter {m : ℕ} (u : Equiv.Perm (Fin m))
    {V : Set (Fin m → ℂ)} (hV : IsOpen V ∧ Dense V) :
    IsOpen ((fun (s : Fin m → ℂ) i => s (u.symm i)) ⁻¹' V) ∧
      Dense ((fun (s : Fin m → ℂ) i => s (u.symm i)) ⁻¹' V) := by
  let e := Homeomorph.piCongrLeft (Y := fun _ : Fin m => ℂ) u
  have he : (e : (Fin m → ℂ) → Fin m → ℂ) = fun s i => s (u.symm i) := by
    funext s i
    simp [e, Homeomorph.piCongrLeft_apply]
  rw [← he]
  exact ⟨hV.1.preimage e.continuous, hV.2.preimage e.isOpenMap⟩

/-- Every presentation has an open dense regular set. -/
theorem MeromorphicFamily.open_dense_regular
    {C : BlockShape N} {ρ : Blocks F C} {θ : (Fin B.length → ℂ) → Fin C.length → ℂ}
    (P : MeromorphicFamily π ρ id θ) :
    IsOpen {s | P.IsRegularAt s} ∧ Dense {s | P.IsRegularAt s} :=
  ⟨isOpen_ne.preimage P.den_differentiable.continuous,
    Analysis.SeveralComplex.dense_ne_zero P.den_differentiable fun e =>
      let ⟨s, hs⟩ := P.den_ne_zero
      hs (congrFun e s)⟩

/-- At a common regular parameter, one can clear the presentation denominators
in a weighted composition identity. -/
theorem weighted_value_comp_iff_cleared
    {P : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ)}
    {Q : MeromorphicFamily (permutedBlocks σ π)
      (permutedBlocks (B := permutedShape B σ) τ (permutedBlocks σ π)) id
      (permutedParameter (B := permutedShape B σ) τ)}
    {R : MeromorphicFamily π (permutedBlocks (τ * σ) π) id (permutedParameter (τ * σ))}
    {s : Fin B.length → ℂ} (hP : P.IsRegularAt s) (hQ : Q.IsRegularAt (permutedParameter σ s))
    (hR : R.IsRegularAt s) (u v : ℂ) :
    u • (Q.value (permutedParameter σ s)).1.comp (P.value s).1 = v • (R.value s).1 ↔
      (u * R.den s) • (Q.num (permutedParameter σ s)).1.comp (P.num s).1 =
        (v * (P.den s * Q.den (permutedParameter σ s))) • (R.num s).1 := by
  let p := P.den s
  let q := Q.den (permutedParameter σ s)
  let r := R.den s
  let A := (Q.num (permutedParameter σ s)).1.comp (P.num s).1
  let C := (R.num s).1
  change u • (q⁻¹ • (Q.num (permutedParameter σ s)).1).comp (p⁻¹ • (P.num s).1) =
    v • (r⁻¹ • C) ↔ (u * r) • A = (v * (p * q)) • C
  rw [LinearMap.comp_smul, LinearMap.smul_comp, smul_smul]
  simp only [smul_smul]
  change (u * p⁻¹ * q⁻¹) • A = (v * r⁻¹) • C ↔ (u * r) • A = (v * (p * q)) • C
  have hp : p ≠ 0 := hP
  have hq : q ≠ 0 := hQ
  have hr : r ≠ 0 := hR
  have h₁ : (p * q * r) * (u * p⁻¹ * q⁻¹) = u * r := by field_simp
  have h₂ : (p * q * r) * (v * r⁻¹) = v * (p * q) := by field_simp
  rw [← (smul_right_injective _ (mul_ne_zero (mul_ne_zero hp hq) hr)).eq_iff,
    smul_smul, smul_smul, h₁, h₂]

/-- Clearing the three presentation denominators gives the numerator form of
an unweighted composition identity at a common regular parameter. -/
theorem value_comp_iff_cleared
    {P : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ)}
    {Q : MeromorphicFamily (permutedBlocks σ π)
      (permutedBlocks (B := permutedShape B σ) τ (permutedBlocks σ π)) id
      (permutedParameter (B := permutedShape B σ) τ)}
    {R : MeromorphicFamily π (permutedBlocks (τ * σ) π) id (permutedParameter (τ * σ))}
    {s : Fin B.length → ℂ} (hP : P.IsRegularAt s) (hQ : Q.IsRegularAt (permutedParameter σ s))
    (hR : R.IsRegularAt s) :
    (Q.value (permutedParameter σ s)).1.comp (P.value s).1 = (R.value s).1 ↔
      R.den s • (Q.num (permutedParameter σ s)).1.comp (P.num s).1 =
        (P.den s * Q.den (permutedParameter σ s)) • (R.num s).1 := by
  simpa only [one_smul, one_mul] using weighted_value_comp_iff_cleared hP hQ hR 1 1

variable [MeasurableSpace F] (S : ParameterSystem F)

private theorem differentiable_normalizingNumerator (ds : Fin B.length → List S.Param) :
    Differentiable ℂ (normalizingNumerator S σ ds) := by
  let f (ij : Fin B.length × Fin B.length) (s : Fin B.length → ℂ) :=
    (S.pairL (ds ij.1) ((ds ij.2).map S.dual)).denominator (1 + s ij.1 - s ij.2)
  have hf (ij : Fin B.length × Fin B.length) : Differentiable ℂ (f ij) :=
    (S.pairL (ds ij.1) ((ds ij.2).map S.dual)).entire.comp
      (((differentiable_const (1 : ℂ)).add (differentiable_apply ij.1)).sub
        (differentiable_apply ij.2))
  intro s
  exact (HasFDerivAt.finsetProd (u := permutationInversions B.length σ)
    (g := f) fun ij _ => (hf ij s).hasFDerivAt).differentiableAt

private theorem differentiable_normalizingDenominator
    (a : Fˣ) (ds : Fin B.length → List S.Param)
    (hε : ∀ xs ys, Differentiable ℂ fun z => (S.pairEpsilon xs ys a z : ℂ)) :
    Differentiable ℂ (normalizingDenominator S σ ds a) := by
  let f (ij : Fin B.length × Fin B.length) (s : Fin B.length → ℂ) :=
    (S.pairL (ds ij.1) ((ds ij.2).map S.dual)).denominator (s ij.1 - s ij.2) *
      (S.pairEpsilon (ds ij.1) ((ds ij.2).map S.dual) a (s ij.1 - s ij.2) : ℂ)
  have hf (ij : Fin B.length × Fin B.length) : Differentiable ℂ (f ij) := by
    have hdiff : Differentiable ℂ (fun s : Fin B.length → ℂ => s ij.1 - s ij.2) :=
      (differentiable_apply ij.1).sub (differentiable_apply ij.2)
    exact ((S.pairL (ds ij.1) ((ds ij.2).map S.dual)).entire.comp hdiff).mul
      ((hε (ds ij.1) ((ds ij.2).map S.dual)).comp hdiff)
  intro s
  exact (HasFDerivAt.finsetProd (u := permutationInversions B.length σ)
    (g := f) fun ij _ => (hf ij s).hasFDerivAt).differentiableAt

/-- Normalization multiplies the denominator by the numerator of the normalizing
factor and both numerators by its denominator. -/
theorem exists_normalizedPresentation_of_unnormalized (a : Fˣ)
    (hε : ∀ xs ys, Differentiable ℂ fun z => (S.pairEpsilon xs ys a z : ℂ))
    {ds : Fin B.length → List S.Param} (hds : IsBlockParameters S π ds)
    {U : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ)}
    (hU : IsUnnormalizedPresentation (S.selfDualMeasure a) σ π U) :
    ∃ P : MeromorphicFamily π (permutedBlocks σ π) id (permutedParameter σ),
      IsNormalizedPresentation S a σ π P := by
  obtain ⟨ho, hh⟩ := normalizingNumerator_nonzero_open_dense S σ ds
  obtain ⟨s, hns, hUs⟩ := (hh.inter_of_isOpen_left U.open_dense_regular.2 ho).nonempty
  exact ⟨normalizePresentation U hε ⟨s, hns, hUs⟩,
    normalizePresentation_isNormalized hds hU hε ⟨s, hns, hUs⟩⟩

/-- Real pair epsilon factors are entire functions of the complex parameter. -/
theorem differentiable_realParameterSystem_pairEpsilon (a : ℝˣ)
    (xs ys : List realParameterSystem.Param) :
    Differentiable ℂ fun z => (realParameterSystem.pairEpsilon xs ys a z : ℂ) :=
  differentiable_realEpsilon _ _ _ _

/-- Complex pair epsilon factors are entire functions of the complex parameter. -/
theorem differentiable_complexParameterSystem_pairEpsilon (a : ℂˣ)
    (xs ys : List complexParameterSystem.Param) :
    Differentiable ℂ fun z => (complexParameterSystem.pairEpsilon xs ys a z : ℂ) :=
  differentiable_complexEpsilon _ _ _ _

omit [MeasurableSpace F] in
private theorem weylRepresentative_identity :
    weylRepresentative F B (1 : Equiv.Perm (Fin B.length)) = 1 := by
  have h := weylRepresentative_mul_of_length_additive (B := B) F (σ := 1) (τ := 1)
    (by simp [permutationInversionCount_one])
  let w := weylRepresentative F B (1 : Equiv.Perm (Fin B.length))
  rw [one_mul] at h
  change w = w * w at h
  exact mul_right_cancel (h.symm.trans (one_mul w).symm)

omit [MeasurableSpace F] in
private theorem inversionRadical_identity
    (x : InversionCoordinates B (1 : Equiv.Perm (Fin B.length)) → F) :
    inversionRadical F B 1 x = 1 := by
  let C := permutedShape B (1 : Equiv.Perm (Fin B.length))
  have hzero : (fun (ij : C.UpperPair) (a : Fin (C.size ij.1.1)) (b : Fin (C.size ij.1.2)) =>
      if h : ij.1.2 < ij.1.1 then x ⟨⟨ij, h⟩, (a, b)⟩ else 0) = fun _ _ _ => 0 := by
    funext ij a b
    exact dite_eq_right (not_lt_of_ge ij.2.le)
  change C.radicalMatrix F (fun ij a b =>
    if h : ij.1.2 < ij.1.1 then x ⟨⟨ij, h⟩, (a, b)⟩ else 0) = 1
  rw [hzero]
  apply Units.ext
  ext i j
  change C.sigmaRadicalMatrix F (fun _ _ _ => 0) (C.indexEquiv.symm i) (C.indexEquiv.symm j) =
    (1 : Matrix (Fin N) (Fin N) F) i j
  simp [BlockShape.sigmaRadicalMatrix, Matrix.one_apply]

private theorem intertwiningIntegral_identity_value
    (μ : AdditiveHaarMeasure F) {s : Fin B.length → ℂ}
    {A : InducedMap π s (permutedBlocks 1 π) (permutedParameter 1 s)}
    (hA : IsIntertwiningIntegral μ 1 π s A) :
    A.1 = LinearMap.id := by
  let : IsEmpty (InversionCoordinates B (1 : Equiv.Perm (Fin B.length))) :=
    ⟨fun x => (not_lt_of_ge x.1.1.2.le) x.1.2⟩
  apply LinearMap.ext
  intro f
  apply Subtype.ext
  funext g
  change (A.1 f).1 g = f.1 g
  have h := (hA f g).2
  rw [Measure.pi_of_empty (x := fun _ => 0), integral_dirac] at h
  simpa only [weylRepresentative_identity, inversionRadical_identity, inv_one, one_mul] using h.symm

/-- At regular parameters every normalized presentation of the identity
permutation acts by the identity. -/
theorem normalized_identity_value {a : Fˣ}
    {P : MeromorphicFamily π (permutedBlocks 1 π) id (permutedParameter 1)}
    (hP : IsNormalizedPresentation S a 1 π P)
    {s : Fin B.length → ℂ} (hs : P.IsRegularAt s) :
    (P.value s).1 = LinearMap.id :=
  congrArg Subtype.val (normalizedValue_one S a (π := π) (s := s) (A := P.value s)
    ⟨P, hP, hs, rfl⟩)

end Langlands.NormalizedIntertwining.Archimedean
