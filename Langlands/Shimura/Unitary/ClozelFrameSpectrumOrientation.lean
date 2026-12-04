import Langlands.Automorphic.CuspidalSpectralUnitaryForm
import Mathlib.NumberTheory.NumberField.InfinitePlace.Embeddings
import Langlands.Global.Arithmetic.HarrisSetup
import Langlands.Representation.Unramified.UnitarySpectrumConjugation
import Mathlib.Analysis.Complex.Polynomial.Basic

/-! # Orientation of a right-frame spectrum -/

noncomputable section

open NumberField Langlands.Global Langlands.Automorphic Langlands.Unramified

set_option maxHeartbeats 750000
set_option maxRecDepth 4096

namespace Langlands.Shimura

/-- The embedding used to express a right-frame polynomial in the orientation
of a unitarizable ordinary spectrum. -/
def clozelFrameEmbedding {K : Type*} [Field K] (j : K →+* ℂ) : K →+* ℂ :=
  NumberField.ComplexEmbedding.conjugate j

/-- Conjugate the values of a Hecke character on the same idele class group. -/
def clozelConjugateHeckeCharacter {F : Type*} [Field F] [NumberField F]
    (χ : HeckeCharacter F) : HeckeCharacter F where
  toFun x := star (χ x)
  map_one' := by simp
  map_mul' x y := by simp [mul_comm]
  continuous_toFun := continuous_star.comp χ.continuous

@[simp] theorem clozelConjugateHeckeCharacter_finiteComponent
    {F : Type*} [Field F] [NumberField F] (χ : HeckeCharacter F) (v : Global.FinitePlace F)
    (x : (FiniteCompletion F v)ˣ) :
    (clozelConjugateHeckeCharacter χ).finiteComponent v x =
      star (χ.finiteComponent v x) :=
  rfl

/-- Conjugating the values exchanges the two integral exponents at each
complex place. -/
theorem isAlgebraic_clozelConjugateHeckeCharacter
    {F : Type*} [Field F] [NumberField F] [IsTotallyComplex F]
    {χ : HeckeCharacter F} (hχ : Harris.IsAlgebraic χ) :
    Harris.IsAlgebraic (clozelConjugateHeckeCharacter χ) := by
  obtain ⟨a, ha⟩ := hχ
  refine ⟨a.conjugate, ?_⟩
  apply ContinuousMonoidHom.ext
  intro x
  change star (χ.atInfinity x) = InfinityType.toCharacter a.conjugate x
  rw [ha, InfinityType.toCharacter_apply, InfinityType.toCharacter_apply, star_prod]
  apply Finset.prod_congr rfl
  intro v _
  simp only [star_mul, star_zpow, star_star, InfinityType.conjugate,
    ComplexEmbedding.involutive_conjugate]

/-- If the conjugate of the source spectrum is its inverse, the conjugated
field embedding expresses the inverse-position roots using the source spectrum. -/
theorem roots_map_clozelFrameEmbedding {K : Type*} [Field K] (j : K →+* ℂ)
    (P : Polynomial K) {n : ℕ} (s : Eigenvalues n) (q : ℝ) (a : ℂ)
    (hs : conjSpectrum s = s.map (fun t => t⁻¹))
    (hP : (P.map j).roots =
      (s : Multiset ℂˣ).map fun t : ℂˣ => (q : ℂ) * a * ((t⁻¹ : ℂˣ) : ℂ)) :
    (P.map (clozelFrameEmbedding j)).roots =
      (s : Multiset ℂˣ).map fun t : ℂˣ => (q : ℂ) * star a * (t : ℂ) := by
  have hj : clozelFrameEmbedding j = (starRingEnd ℂ).comp j :=
    RingHom.ext fun _ => rfl
  rw [hj, ← Polynomial.map_map,
    (IsAlgClosed.splits (P.map j)).roots_map, hP]
  have h : (s : Multiset ℂˣ).map (fun t : ℂˣ => t⁻¹) =
      (s : Multiset ℂˣ).map (Units.map (starRingEnd ℂ).toMonoidHom) := by
    simpa only [Sym.coe_map, coe_conjSpectrum] using
      congrArg (fun t : Eigenvalues n => (t : Multiset ℂˣ)) hs.symm
  have h₁ : (s : Multiset ℂˣ).map (fun t : ℂˣ => (q : ℂ) * a * ((t⁻¹ : ℂˣ) : ℂ)) =
      ((s : Multiset ℂˣ).map (fun t : ℂˣ => t⁻¹)).map (fun t : ℂˣ => (q : ℂ) * a * (t : ℂ)) := by
    rw [Multiset.map_map]
    rfl
  rw [h₁, h, Multiset.map_map, Multiset.map_map]
  congr 1
  funext t
  change starRingEnd ℂ ((q : ℂ) * a * starRingEnd ℂ (t : ℂ)) =
    (q : ℂ) * star a * (t : ℂ)
  simp only [map_mul, Complex.conj_ofReal, Complex.conj_conj]
  rfl

section Cuspidal

variable {F : Type} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]
  {r : ℕ} {S : CuspidalOperatorRealization F r}

private local instance (n : ℕ) : AddCommGroup (RationalInvariantFunctions F n) :=
  Submodule.addCommGroup _
private local instance (n : ℕ) : AddCommGroup (ContinuousRationalFunctions F n) :=
  Submodule.addCommGroup _
private local instance (n : ℕ) : AddCommGroup (FiniteSmoothRationalFunctions F n) :=
  Submodule.addCommGroup _
private local instance (n : ℕ) : AddCommGroup (AutomorphicForms F n) :=
  Submodule.addCommGroup _
private local instance (n : ℕ) : AddCommGroup (StableAutomorphicFunctions F n) :=
  Submodule.addCommGroup _
private local instance {n : ℕ} (A : OperatorRealization F n) : AddCommGroup A.Space :=
  Submodule.addCommGroup _

/-- The prescribed ordinary spectral system has the conjugate-inverse identity
at every place where it specifies eigenvalues. -/
theorem conjSpectrum_eq_inv_cuspidalSpectralPresentation
    (P : CuspidalSpectralPresentation.{0, 0} S) (b : S.realization.UnitaryForm)
    (v : Global.FinitePlace F) (hv : v ∉ P.exceptional)
    (hI : (P.localComponent v).IsIrreducible) (hA : (P.localComponent v).IsAdmissible) :
    conjSpectrum (P.spectralSystem.eigenvalues v hv) =
      (P.spectralSystem.eigenvalues v hv).map (fun t => t⁻¹) := by
  letI : TopologicalSpace (FiniteLocalGL F (r + 1) v) :=
    (CompletionPadic.padicField v).canonicalGeneralLinearTopology (r + 1)
  have hAunit : Langlands.IsUnitarizable (P.localComponent v).representation :=
    ⟨P.localUnitaryForm b.finiteForm v⟩
  have hs : HasSphericalHeckeSpectrum (CompletionPadic.padicField v)
      ((P.localComponent v).padicObject hI hA)
      (P.spectralSystem.eigenvalues v hv) := P.hasSpectrum v hv
  exact conjSpectrum_eq_map_inv_of_hasSphericalHeckeSpectrum _ _ hAunit hs

end Cuspidal

end Langlands.Shimura
