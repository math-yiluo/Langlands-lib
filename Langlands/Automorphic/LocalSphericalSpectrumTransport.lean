import Langlands.Automorphic.LocalSphericalHecke

/-! # Transport of spherical spectra along local equivalences -/

noncomputable section

universe u

open Langlands.Global Langlands.Automorphic Langlands.Unramified

namespace Langlands.TraceFormula.StableWeakLiftGluing

attribute [local instance] localSphericalRationalAddCommGroup localSphericalContinuousAddCommGroup
  localSphericalSmoothAddCommGroup localSphericalFormsAddCommGroup localSphericalSpaceAddCommGroup

variable {F : Type u} [Field F] [NumberField F]

/-- The full set of normalized spherical Hecke equations transfers along an equivalence of
irreducible admissible local realizations. -/
theorem hasSpectrum_of_local_equiv {r : ℕ} {v : Langlands.Global.FinitePlace F}
    {A B : LocalRealization F (r + 1) v} (e : A.representation.Equiv B.representation)
    (hI : A.IsIrreducible) (hA : A.IsAdmissible) (s : Eigenvalues (r + 1))
    (h : A.HasSphericalHeckeSpectrum s) : B.HasSphericalHeckeSpectrum s := by
  let A' := A.padicObject hI hA
  let B' := B.padicObject ((isIrreducible_iff_of_equiv e).mp hI)
    ((isAdmissible_iff_of_equiv e).mp hA)
  exact (hasSphericalHeckeSpectrum_iff_of_equiv (CompletionPadic.padicField v)
    (A := A') (B := B') e s).mp h

end Langlands.TraceFormula.StableWeakLiftGluing
