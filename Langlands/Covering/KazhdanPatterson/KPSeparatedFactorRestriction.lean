import Langlands.Covering.KazhdanPatterson.KPStarSpectralProducts
import Mathlib.FieldTheory.Minpoly.Finite

/-! # Irreducible factors under restriction of scalars with coprime conjugates -/

noncomputable section

namespace Langlands.KazhdanPatterson.BlockStar

open _root_.Polynomial UniqueFactorizationMonoid Classical

variable {F L E : Type} [Field F] [Field L] [Field E] [Algebra F L] [Algebra F E]
  [FiniteDimensional F L] [Algebra.IsSeparable F L] [IsAlgClosed E]

/-- The minimal polynomial over the base field of the root of a factor over `L`. -/
def restrictFactor (F : Type) [Field F] {L : Type} [Field L] [Algebra F L] (p : L[X]) : F[X] :=
  minpoly F (AdjoinRoot.root p)

omit [Algebra.IsSeparable F L] in
theorem restrictFactor_monic_irreducible {p : L[X]} (hp : Irreducible p) :
    (restrictFactor F p).Monic ∧ Irreducible (restrictFactor F p) := by
  let : Fact (Irreducible p) := ⟨hp⟩
  let : FiniteDimensional L (AdjoinRoot p) := (AdjoinRoot.powerBasis hp.ne_zero).finite
  let : FiniteDimensional F (AdjoinRoot p) := Module.Finite.trans L _
  have h := Algebra.IsIntegral.isIntegral (R := F) (AdjoinRoot.root p)
  exact ⟨minpoly.monic h, minpoly.irreducible h⟩

/-- Coprimality of the conjugates makes the root primitive over the smaller field. -/
theorem restrictFactor_map {p : L[X]} (hp : Irreducible p) (hm : p.Monic)
    (hc : ∀ σ τ : L →ₐ[F] E, σ ≠ τ → IsCoprime (p.map σ.toRingHom) (p.map τ.toRingHom)) :
    (restrictFactor F p).map (algebraMap F E) = ∏ σ : L →ₐ[F] E, p.map σ.toRingHom ∧
    ∃ e : AdjoinRoot (restrictFactor F p) ≃ₐ[F] AdjoinRoot p,
      e (AdjoinRoot.root _) = AdjoinRoot.root p := by
  let : Fact (Irreducible p) := ⟨hp⟩
  let : FiniteDimensional L (AdjoinRoot p) := (AdjoinRoot.powerBasis hp.ne_zero).finite
  let : FiniteDimensional F (AdjoinRoot p) := Module.Finite.trans L _
  let q := restrictFactor F p
  have hq : aeval (AdjoinRoot.root p) q = 0 := minpoly.aeval _ _
  have hd : p ∣ q.map (algebraMap F L) := by
    rwa [AdjoinRoot.aeval_eq_of_algebra, AdjoinRoot.mk_eq_zero] at hq
  have hdiv : (∏ σ : L →ₐ[F] E, p.map σ.toRingHom) ∣ q.map (algebraMap F E) := by
    apply Fintype.prod_dvd_of_coprime (fun i j => hc i j)
    intro σ
    have he : σ.toRingHom.comp (algebraMap F L) = algebraMap F E := σ.comp_algebraMap
    simpa only [Polynomial.map_map, he] using Polynomial.map_dvd σ.toRingHom hd
  have hdeg : (∏ σ : L →ₐ[F] E, p.map σ.toRingHom).natDegree =
      Module.finrank F (AdjoinRoot p) := by
    rw [natDegree_prod_of_monic _ _ (fun σ _ => hm.map σ.toRingHom),
      ← Module.finrank_mul_finrank F L, PowerBasis.finrank (AdjoinRoot.powerBasis hp.ne_zero),
      AdjoinRoot.powerBasis_dim]
    simp [AlgHom.card]
  obtain ⟨hqm, hqi⟩ := restrictFactor_monic_irreducible (F := F) hp
  have he := eq_of_monic_of_dvd_of_natDegree_le (monic_prod_of_monic _ _ fun σ _ => hm.map σ.toRingHom)
    (hqm.map (algebraMap F E)) hdiv (by
      rw [hdeg, natDegree_map]; exact minpoly.natDegree_le (AdjoinRoot.root p))
  refine ⟨he, ?_⟩
  let : Fact (Irreducible q) := ⟨hqi⟩
  let : FiniteDimensional F (AdjoinRoot q) := (AdjoinRoot.powerBasis hqi.ne_zero).finite
  have hdim : Module.finrank F (AdjoinRoot q) = Module.finrank F (AdjoinRoot p) := by
    rw [PowerBasis.finrank (AdjoinRoot.powerBasis hqi.ne_zero), AdjoinRoot.powerBasis_dim,
      ← hdeg, ← he, natDegree_map]
  let f := AdjoinRoot.liftAlgHom q (Algebra.ofId F (AdjoinRoot p)) (AdjoinRoot.root p) hq
  have hsurj := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
    (f := f.toLinearMap) hdim).mp f.injective
  exact ⟨AlgEquiv.ofBijective f ⟨f.injective, hsurj⟩,
    AdjoinRoot.liftAlgHom_root q (Algebra.ofId F (AdjoinRoot p)) (AdjoinRoot.root p) hq⟩

/-- Normalized factors of the base polynomial in terms of normalized factors over
its coordinate fields, counted with multiplicity. -/
def SeparatedFactorRestriction (F E : Type) [Field F] [Field E] [Algebra F E] [IsAlgClosed E] : Prop :=
  ∀ (ι : Type) [Fintype ι] (L : ι → Type) [∀ i, Field (L i)] [∀ i, Algebra F (L i)]
    [∀ i, FiniteDimensional F (L i)] [∀ i, Algebra.IsSeparable F (L i)]
    (P : F[X]) (Q : ∀ i, (L i)[X]), (∀ i, (Q i).Monic) →
    P.map (algebraMap F E) = ∏ i, ∏ σ : L i →ₐ[F] E, (Q i).map σ.toRingHom →
    (∀ i (σ τ : L i →ₐ[F] E), σ ≠ τ → IsCoprime ((Q i).map σ.toRingHom) ((Q i).map τ.toRingHom)) →
    normalizedFactors P = ∑ i, (normalizedFactors (Q i)).map (restrictFactor F)

theorem separatedFactorRestriction : SeparatedFactorRestriction F E := by
  intro ι _ K _ _ _ _ P Q hm hP hc
  let t (i : ι) := (normalizedFactors (Q i)).map (restrictFactor F)
  have ht (i : ι) : (t i).prod.map (algebraMap F E) = ∏ σ : K i →ₐ[F] E, (Q i).map σ.toRingHom := by
    unfold t
    rw [Polynomial.map_multiset_prod, Multiset.map_map]
    have he (p : (K i)[X]) (hp : p ∈ normalizedFactors (Q i)) :
        (restrictFactor F p).map (algebraMap F E) = ∏ σ : K i →ₐ[F] E, p.map σ.toRingHom := by
      obtain ⟨hir, hpm, hd⟩ := (Polynomial.mem_normalizedFactors_iff (hm i).ne_zero).mp hp
      exact (restrictFactor_map hir hpm fun σ τ h => ((hc i σ τ h).of_isCoprime_of_dvd_left
        (Polynomial.map_dvd σ.toRingHom hd)).of_isCoprime_of_dvd_right
          (Polynomial.map_dvd τ.toRingHom hd)).1
    simp only [Function.comp_def]
    rw [Multiset.map_congr rfl he, Multiset.prod_map_prod]
    refine Finset.prod_congr rfl fun σ _ => ?_
    rw [← Polynomial.map_multiset_prod, prod_normalizedFactors_eq (hm i).ne_zero, (hm i).normalize_eq_self]
  have hp : P = (∑ i, t i).prod := by
    apply Polynomial.map_injective _ (algebraMap F E).injective
    rw [hP, Multiset.prod_sum, Polynomial.map_prod]
    exact Finset.prod_congr rfl fun i _ => (ht i).symm
  have hh (p : F[X]) (h : p ∈ ∑ i, t i) : p.Monic ∧ Irreducible p := by
    obtain ⟨i, _, hi⟩ := Multiset.mem_sum.mp h
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hi
    exact restrictFactor_monic_irreducible (prime_of_normalized_factor _ hq).irreducible
  rw [hp, normalizedFactors_prod_eq _ fun p h => (hh p h).2]
  exact (Multiset.map_congr rfl (fun p h => (hh p h).1.normalize_eq_self)).trans (Multiset.map_id _)

end Langlands.KazhdanPatterson.BlockStar
