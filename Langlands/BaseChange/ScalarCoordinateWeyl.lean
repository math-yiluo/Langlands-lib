import Langlands.BaseChange.SeparatedWeylProduct
import Langlands.BaseChange.ScalarCoordinateRegularity
import Mathlib.RingTheory.Norm.Transitivity

/-! # The Weyl product for restriction of scalars with separated roots -/

noncomputable section

namespace Langlands.BaseChange

open _root_.Matrix JacquetLanglands _root_.Polynomial

variable {F E : Type*} [Field F] [Field E] [Algebra F E]
  {ι : Type*} {L : ι → Type*} [∀ i, Field (L i)] [∀ i, Algebra F (L i)]

/-- The images of a generator of a product of fields separate all the embeddings. -/
theorem embeddings_separated_by_generator (x : ∀ i, L i)
    (hx : Function.Surjective (aeval x : F[X] →ₐ[F] (∀ i, L i))) :
    Function.Injective (fun p : Σ i, L i →ₐ[F] E => p.2 (x p.1)) := by
  classical
  rintro ⟨i, σ⟩ ⟨j, τ⟩ (he : σ (x i) = τ (x j))
  have he' (y : ∀ i, L i) : σ (y i) = τ (y j) := by
    obtain ⟨P, rfl⟩ := hx y
    rw [aeval_pi_apply₂, aeval_pi_apply₂, ← aeval_algHom_apply, ← aeval_algHom_apply, he]
  have hij : i = j := by
    by_contra h
    have H := he' (Pi.single i 1)
    rw [Pi.single_eq_same, Pi.single_eq_of_ne (Ne.symm h), map_one, map_zero] at H
    exact one_ne_zero H
  subst j
  have hστ : σ = τ := by
    ext y
    simpa only [Pi.single_eq_same] using he' (Pi.single i y)
  rw [hστ]

/-- The absolute Weyl discriminant of a regular semisimple operator in field coordinates
is the absolute value of a product of norms when the roots from different embeddings
are separated by the images of a generator. -/
def ScalarCoordinateWeyl (F E : Type*) [Field F] [Field E] [Algebra F E] [IsAlgClosed E]
    (v : AbsoluteValue E ℝ) (r : ℕ) : Prop :=
  ∀ (ι : Type*) [Fintype ι] (L : ι → Type*) [∀ i, Field (L i)] [∀ i, Algebra F (L i)]
    [∀ i, FiniteDimensional F (L i)] [∀ i, Algebra.IsSeparable F (L i)]
    (d : ι → ℕ) (e : (Fin r → F) ≃ₗ[F] ∀ i, Fin (d i) → L i)
    (g : GeneralLinear r F) (B : ∀ i, GeneralLinear (d i) (L i)) (x : ∀ i, L i),
    IsRegularSemisimple g → (∀ v i, e (g.val *ᵥ v) i = (B i).val *ᵥ e v i) →
    Function.Surjective (aeval x : F[X] →ₐ[F] (∀ i, L i)) →
    (∀ i j (σ : L i →ₐ[F] E) (τ : L j →ₐ[F] E), σ (x i) ≠ τ (x j) →
      ∀ a b : Eˣ, ((B i).val.charpoly.map σ.toRingHom).IsRoot (a : E) →
        ((B j).val.charpoly.map τ.toRingHom).IsRoot (b : E) → v (1 - (a : E) / b) = 1) →
    v (algebraMap F E (weylDiscriminant g)) =
      v (algebraMap F E (∏ i, Algebra.norm F (weylDiscriminant (B i))))

set_option maxHeartbeats 600000 in
theorem scalarCoordinateWeyl [IsAlgClosed E] (v : AbsoluteValue E ℝ) {r : ℕ} :
    ScalarCoordinateWeyl F E v r := by
  classical
  intro ι _ L _ _ _ _ d e g B x hg he hx hsep
  let J := Σ i, L i →ₐ[F] E
  have hc : (∑ p : J, d p.1) = r := by
    have h := e.finrank_eq
    rw [Module.finrank_fintype_fun_eq_card, Fintype.card_fin, Module.finrank_pi_fintype] at h
    rw [Fintype.sum_sigma]
    simpa only [Module.finrank_pi_fintype, Finset.sum_const, Finset.card_univ,
      AlgHom.card, Fintype.card_fin, smul_eq_mul, Nat.mul_comm] using h.symm
  have hdvd (i : ι) (σ : L i →ₐ[F] E) :
      (B i).val.charpoly.map σ.toRingHom ∣ g.val.charpoly.map (algebraMap F E) := by
    let q : (Fin r → F) →ₗ[F] (Fin (d i) → L i) := (LinearMap.proj i).comp e.toLinearMap
    have hq : Function.Surjective q := by
      intro y
      refine ⟨e.symm (Pi.single i y), ?_⟩
      change e (e.symm _) i = y
      rw [e.apply_symm_apply, Pi.single_eq_same]
    have hd := scalarCoordinateCharpoly r (d i) g.val (B i).val q hq (fun w => he w i)
    have hσ : σ.toRingHom.comp (algebraMap F (L i)) = algebraMap F E := σ.comp_algebraMap
    simpa only [Polynomial.map_map, hσ] using Polynomial.map_dvd σ.toRingHom hd
  have h := separatedWeylProduct (r := r) (algebraMap F E) v g hg (IsAlgClosed.splits _)
    J (fun p => L p.1) (fun p => p.2.toRingHom) (fun p => d p.1) (fun p => B p.1)
    hc (fun p => hdvd p.1 p.2) (fun p q hpq => hsep p.1 q.1 p.2 q.2
      (fun heq => hpq (embeddings_separated_by_generator (E := E) x hx heq)))
  rw [h, Fintype.prod_sigma, map_prod, map_prod]
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Algebra.norm_eq_prod_embeddings, map_prod]
  rfl

end Langlands.BaseChange
