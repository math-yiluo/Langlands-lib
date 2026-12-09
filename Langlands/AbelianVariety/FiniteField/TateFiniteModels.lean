import Langlands.AbelianVariety.FiniteField.PolarizedFiniteness
import Langlands.AbelianScheme.AmpleSectionIsogenyDegree
import Langlands.AbelianScheme.Tate.TwoPowerTorsionDensityReduction

/-!
# Finite sets of models of polarized abelian varieties

For fixed dimension and polarization degree over a finite field, the
underlying abelian schemes admit a finite set of representatives.
-/

open AlgebraicGeometry CategoryTheory

namespace Langlands.AbelianScheme.PolarizedFiniteLevel

universe u

/-- Tate's finiteness hypothesis for polarized abelian schemes admitting an isogeny
to `A` of `ℓ`-power degree. -/
def TateFinitenessHypothesis {k : Type u} [Field k] (P : Prerequisites.{u})
    (A : AbelianScheme (Spec (.of k))) (d ℓ : ℕ) : Prop :=
  ∃ C : Finset (AbelianScheme (Spec (.of k))),
    ∀ (B : AbelianScheme (Spec (.of k))) (W : DualWitness B) (μ : B ⟶ W.dual P)
      (f : B ⟶ A), W.IsPolarization P μ → HasDegreeSquare μ d → IsIsogeny f →
      (∃ n : ℕ, ∀ a : A.X.left, (hom f).finrank a = ℓ ^ n) →
      ∃ B' ∈ C, Nonempty (B ≅ B')

/-- Every abelian scheme of the given dimension and polarization degree is isomorphic
to a member of a single finite set. -/
theorem exists_finset_polarizable (P : Prerequisites.{u}) (k : Type u) [Field k] [Finite k]
    (g d : ℕ) (hd : 0 < d) :
    ∃ C : Finset (AbelianScheme (Spec (.of k))),
      ∀ (A : AbelianScheme (Spec (.of k))) (_ : A.HasRelativeDimension g)
        (W : DualWitness A) (μ : A ⟶ W.dual P),
        W.IsPolarization P μ → HasDegreeSquare μ d →
        ∃ B ∈ C, Nonempty (A ≅ B) := by
  classical
  let R := polarizedIsoSetoid P (Spec (.of k)) g d 1
  let : Finite (Quotient R) := finite_polarizedIsoClasses P k g d 1 hd
  let : Fintype (Quotient R) := Fintype.ofFinite _
  let model (q : Quotient R) := q.out.abelian
  refine ⟨Finset.univ.image model, ?_⟩
  intro A hA W μ hμ hdeg
  let a : Datum P (Spec (.of k)) g d 1 := ⟨A, hA, W, μ, hμ, hdeg, trivialFullLevel A g⟩
  let q : Quotient R := Quotient.mk R a
  have h : Nonempty (PolarizedIso q.out a) := Quotient.exact (Quotient.out_eq q)
  exact ⟨model q, Finset.mem_image_of_mem model (Finset.mem_univ q), h.map (·.abelianIso.symm)⟩

/-- Tate's finiteness hypothesis holds over a finite field. -/
theorem tateFinitenessHypothesis_of_finiteField {k : Type u} [Field k] [Finite k]
    (P : Prerequisites.{u}) (A : AbelianScheme (Spec (.of k))) (d ℓ : ℕ) (hd : 0 < d) :
    TateFinitenessHypothesis P A d ℓ := by
  obtain ⟨g, hg⟩ := Tate.exists_hasRelativeDimension A
  obtain ⟨C, hC⟩ := exists_finset_polarizable P k g d hd
  refine ⟨C, fun B W μ f hμ hdeg hf _ => ?_⟩
  let : IsFinite (hom f) := hf.1
  let : Flat (hom f) := hf.2.1
  obtain ⟨g', hg'⟩ := Tate.exists_hasRelativeDimension B
  have hgB : B.HasRelativeDimension g :=
    (eq_dimension_of_finite_flat (groupHom f).hom.hom hg' hg) ▸ hg'
  exact hC B hgB W μ hμ hdeg

end Langlands.AbelianScheme.PolarizedFiniteLevel

#print axioms Langlands.AbelianScheme.PolarizedFiniteLevel.exists_finset_polarizable
#print axioms Langlands.AbelianScheme.PolarizedFiniteLevel.tateFinitenessHypothesis_of_finiteField
