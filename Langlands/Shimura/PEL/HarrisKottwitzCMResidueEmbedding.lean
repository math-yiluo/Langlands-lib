import Langlands.Shimura.PEL.HarrisKottwitzResidueSeparation
import Langlands.Shimura.Unitary.KottwitzLocalTestDatum
import Mathlib.NumberTheory.RamificationInertia.Unramified
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # Reduction of the geometric CM embeddings -/
noncomputable section
namespace Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
open NumberField KottwitzLocal KottwitzUnramified IsLocalRing
variable {p : ℕ} [Fact p.Prime] {K : Type*} [Field K] [NumberField K]
    (θ : ℂ →+* PadicAlgCl p)

/-- The integral restriction of the embedding used for the label `i`. -/
def cmIntegralEmbedding (i : K →+* ℂ) : 𝓞 K →+* geometricIntegers p :=
  ((θ.comp i).comp (algebraMap (𝓞 K) K)).codRestrict (geometricIntegers p)
    (valuation_embedding_le_one (harrisValuation p θ) i)

/-- Specialization of the integral restriction to the geometric residue field. -/
def cmResidueEmbedding (i : K →+* ℂ) : 𝓞 K →+* ResidueField (geometricIntegers p) :=
  (residue _).comp (cmIntegralEmbedding θ i)

theorem cmResidueEmbedding_eq_zero (i : K →+* ℂ) (x : 𝓞 K) :
    cmResidueEmbedding θ i x = 0 ↔ x ∈ (harrisPlace p θ i).1.asIdeal := by
  change residue _ (cmIntegralEmbedding θ i x) = 0 ↔ _
  rw [residue_eq_zero_iff]
  exact (Valuation.Integer.not_isUnit_iff_valuation_lt_one
    (v := (PadicAlgCl.valued p).v) (x := cmIntegralEmbedding θ i x))

private theorem int_surjective : Function.Surjective (algebraMap ℤ (𝓞 ℚ)) := by
  intro x
  let e := Rat.IsIntegralClosure.intEquiv (𝓞 ℚ)
  exact ⟨e x, e.injective (by simp)⟩

/-- At an unramified prime, specialization still separates all the labels,
including those giving the same place. -/
theorem cmResidueEmbedding_injective (hu : IsUnramifiedAt (rationalPrimePlace p) K) :
    Function.Injective (cmResidueEmbedding θ (K := K)) := by
  intro i j h
  let P := (harrisPlace p θ i).1.asIdeal
  have : Ring.HasFiniteQuotients (𝓞 ℚ) := .of_module_finite ℤ _
  have : Algebra.IsUnramifiedAt (𝓞 ℚ) P :=
    Ideal.ramificationIdx_eq_one_iff.mp (hu (harrisPlace p θ i))
  have : Algebra.FormallyUnramified ℤ (𝓞 ℚ) :=
    Algebra.FormallyUnramified.of_surjective (Algebra.ofId ℤ (𝓞 ℚ)) int_surjective
  have : Algebra.IsUnramifiedAt ℤ P :=
    Algebra.FormallyUnramified.comp ℤ (𝓞 ℚ) (Localization.AtPrime P)
  have hi (x : P.primeCompl) : cmResidueEmbedding θ i x ≠ 0 :=
    fun hx => x.property ((cmResidueEmbedding_eq_zero θ i x).mp hx)
  have he := unramifiedAt_separation P (cmIntegralEmbedding θ i).toIntAlgHom
    (cmIntegralEmbedding θ j).toIntAlgHom
    (fun x => (residue_ne_zero_iff_isUnit _).mp (hi x))
    (fun x => (residue_ne_zero_iff_isUnit _).mp (h ▸ hi x : cmResidueEmbedding θ j x ≠ 0))
    (residue _) (RingHom.congr_fun h)
  apply IsFractionRing.ringHom_ext (A := 𝓞 K)
  intro x
  exact θ.injective (congrArg Subtype.val (DFunLike.congr_fun he x))

/-- The order of the center supplies all scalar tuples after taking the span
in a geometric residue field. -/
theorem span_cmResidueEmbedding (hu : IsUnramifiedAt (rationalPrimePlace p) K)
    {k : Type*} [Field k] (r : ResidueField (geometricIntegers p) →+* k) :
    Submodule.span k (Set.range fun x : 𝓞 K => fun i : K →+* ℂ =>
      r (cmResidueEmbedding θ i x)) = ⊤ := by
  let f := fun i : K →+* ℂ => (r.comp (cmResidueEmbedding θ i)).toMonoidHom
  have hf : Function.Injective f := by
    intro i j h
    apply cmResidueEmbedding_injective θ hu
    exact RingHom.ext fun x => r.injective (DFunLike.congr_fun h x)
  exact (span_flip_eq_top_iff_linearIndependent (f := fun i x => f i x)).mpr
    ((linearIndependent_monoidHom (𝓞 K) k).comp f hf)

end Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
