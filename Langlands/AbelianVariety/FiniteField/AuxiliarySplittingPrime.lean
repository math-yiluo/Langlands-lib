import Langlands.Algebra.CentralSimple.LandherrSplitPlace
import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.FieldTheory.SplittingField.Construction
import Mathlib.NumberTheory.Padics.HeightOneSpectrum

/-! # A splitting prime for a rational polynomial -/

noncomputable section

open NumberField IsDedekindDomain Polynomial
open Langlands.Global.AdelicFunctoriality
open scoped Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.AbelianVariety

local instance (p : Nat.Primes) : Fact p.1.Prime := ⟨p.2⟩

/-- The polynomial splits into linear factors over the indicated padic field. -/
def SplitsOverPadic (f : ℚ[X]) (p : Nat.Primes) : Prop :=
  (f.map (algebraMap ℚ ℚ_[p])).Splits

/-- A separable rational polynomial splits over a padic field at a prime
outside any prescribed finite set. -/
theorem exists_splitsOverPadic (f : ℚ[X]) (hf : f.Separable) (S : Finset Nat.Primes) :
    ∃ p : Nat.Primes, p ∉ S ∧ SplitsOverPadic f p := by
  let K := f.SplittingField
  let : NumberField K := NumberField.of_module_finite ℚ K
  let : IsGalois ℚ K := IsGalois.of_separable_splitting_field hf
  let primes := Rat.HeightOneSpectrum.primesEquiv (R := 𝓞 ℚ)
  let T := S.map primes.symm.toEmbedding
  obtain ⟨v, hv, w, hw, hu, hFrob⟩ :=
    Langlands.Global.chebotarevPrimeRealizationStatement ℚ K 1 T
  let : w.asIdeal.LiesOver v.asIdeal := hw
  let : Algebra.IsUnramifiedAt (𝓞 ℚ) w.asIdeal := hu
  have hdeg := Langlands.CentralSimple.Landherr.localDegree_eq_one_of_identity_frobenius
    v w hFrob
  let e : v.adicCompletion ℚ ≃ₐ[v.adicCompletion ℚ] w.adicCompletion K :=
    AlgEquiv.ofBijective (Algebra.ofId _ _)
      (Algebra.finrank_eq_one_iff_bijective_algebraMap.mp hdeg)
  let g : K →ₐ[ℚ] ℚ_[primes v] :=
    ((Rat.HeightOneSpectrum.adicCompletion.padicEquiv v).toAlgEquiv.toRingEquiv.toRingHom.comp
      (e.symm.toRingEquiv.toRingHom.comp (algebraMap K (w.adicCompletion K)))).toRatAlgHom
  refine ⟨primes v, fun h => hv (Finset.mem_map.mpr ⟨_, h, primes.symm_apply_apply v⟩), ?_⟩
  change (f.map (algebraMap ℚ ℚ_[primes v])).Splits
  have h := (Polynomial.SplittingField.splits f).map (g : K →+* ℚ_[primes v])
  rwa [Polynomial.map_map, AlgHom.comp_algebraMap] at h

end Langlands.AbelianVariety

#print axioms Langlands.AbelianVariety.exists_splitsOverPadic
