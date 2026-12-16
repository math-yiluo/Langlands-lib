import Langlands.GaloisCohomology.FiniteField.GeometricEvaluation
import Langlands.GaloisCohomology.Local.Unramified
import Langlands.Cohomology.Profinite.H1TorsionProof
import WeilConjectures.SixFunctors.Finite.FiniteFieldAbsoluteGalois

/-!
# Geometric Frobenius as a generator and evaluation on continuous cocycles
-/

namespace Langlands.ProfiniteCohomology

universe u

/-- Inversion preserves the dense cyclic subgroup. Negating each cyclic quotient
map keeps the kernel and sends the inverse generator to the class of `1`. -/
theorem IsZHatGenerator.inv {G : Type*} [Group G] [TopologicalSpace G]
    {σ : G} (hσ : IsZHatGenerator σ) : IsZHatGenerator σ⁻¹ := by
  refine ⟨?_, fun n hn => ?_⟩
  · simpa only [IsTopologicalGenerator, Subgroup.zpowers_inv] using hσ.dense
  · obtain ⟨f, hf, hfσ⟩ := hσ.exists_hom n hn
    refine ⟨f⁻¹, ?_, by simp [hfσ]⟩
    have hker : (f⁻¹).ker = f.ker := by
      ext x
      simp [MonoidHom.mem_ker]
    rwa [hker]

/-- The geometric Frobenius of a finite field is a generator of `Ẑ`-type. -/
theorem isZHatGenerator_geometricFrobenius (k : Type u) [Field k] [Finite k] :
    IsZHatGenerator (FiniteField.geometricFrobenius k (AlgebraicClosure k)) := by
  let := Fintype.ofFinite k
  obtain ⟨φ, hφ, _, e, he⟩ := finiteField_absoluteGaloisGroup k (AlgebraicClosure k)
  have hgen : IsZHatGenerator (e φ) := by
    rw [he]
    exact isZHatGenerator_frobenius_one
  have harith : IsZHatGenerator φ := by
    simpa only [ContinuousMulEquiv.symm_apply_apply] using hgen.map_continuousMulEquiv e.symm
  have hgeom : FiniteField.geometricFrobenius k (AlgebraicClosure k) = φ⁻¹ := by
    ext x
    rw [FiniteField.geometricFrobenius_eq_iff, Nat.card_eq_fintype_card, ← hφ]
    exact φ.apply_symm_apply x
  rw [hgeom]
  exact harith.inv

/-- Evaluation at geometric Frobenius identifies continuous first cohomology
with the additive torsion in the coinvariants. -/
theorem geometricEvaluation : GeometricEvaluationStatement.{u} := by
  intro k _ _ σ
  have hσ : IsZHatGenerator σ := isZHatGenerator_geometricFrobenius k
  refine ⟨hσ, ?_⟩
  intro R _ A _
  have hrange := (h1EvalTorsion R _ σ hσ A).2
  let f := (H1Eval A σ).hom.toAddMonoidHom.codRestrict
    (AddCommGroup.torsion (A ⧸ LinearMap.range (A.ρ σ - 1)))
    (fun x => (hrange _).mp ⟨x, rfl⟩)
  have hf : Function.Bijective f := by
    constructor
    · intro x y hxy
      exact H1Eval_injective A hσ.dense (congrArg Subtype.val hxy)
    · intro y
      obtain ⟨x, hx⟩ := (hrange y.val).mpr y.property
      exact ⟨x, Subtype.ext hx⟩
  exact ⟨AddEquiv.ofBijective f hf, H1Eval_cohomology_class_apply A σ⟩

end Langlands.ProfiniteCohomology
