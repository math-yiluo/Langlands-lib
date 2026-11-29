import Langlands.Algebra.CentralSimple.NumberFieldUnitaryNormTorusApproximation
import Langlands.Algebra.CentralSimple.NumberFieldUnitaryNormTorusStatement
import Langlands.Algebra.CentralSimple.NumberFieldUnitaryAlmostAllEmbeddingStatement
import Langlands.Algebra.CentralSimple.NumberFieldUnitaryRegularLocalStatement
import Langlands.Algebra.CentralSimple.NumberFieldUnitaryLocalRootNeighborhoodStatement
import Langlands.Global.Arithmetic.ConjugateReciprocalIrreduciblePlaceStatement
import Langlands.Algebra.CentralSimpleScalarExtension

/-! # Locally embeddable unitary tori from local and approximation statements -/

noncomputable section

universe u

open scoped TensorProduct
open Polynomial

namespace Langlands.CentralSimple

open Langlands.GroupScheme.Quaternionic Langlands.GroupScheme.SU3Root

namespace NormTorus

theorem placeCompletion_nontrivial {F : Type u} [Field F] [NumberField F] :
    ∀ v : Global.Place F, Nontrivial (Global.placeCompletion F v)
  | .inl w => inferInstanceAs (Nontrivial w.Completion)
  | .inr p => inferInstanceAs (Nontrivial (p.adicCompletion F))

variable {F E : Type u} [Field F] [Field E] [Algebra F E]

theorem one_tmul_injective (K : Type u) [CommRing K] [Algebra F K] [Nontrivial K]
    (b : Module.Basis (Fin 2) F E) :
    Function.Injective (fun e : E => (1 : K) ⊗ₜ[F] e) := by
  intro e e' h
  apply b.repr.injective
  ext j
  have := congrArg (fun w => coord K b w j) h
  simp only [coord_one_tmul] at this
  exact (algebraMap F K).injective this

variable [Algebra.IsQuadraticExtension F E] [Algebra.IsSeparable F E]

theorem conjRecip_map (K : Type u) [CommRing K] [Algebra F K] {z : E} {n : ℕ} {g : E[X]}
    (hg : IsConjRecip (F := F) z n g) (i : ℕ) (hi : i ≤ n) :
    (g.map (Algebra.TensorProduct.includeRight : E →ₐ[F] K ⊗[F] E).toRingHom).coeff (n - i) =
      (-1) ^ n * ((1 : K) ⊗ₜ[F] z) *
        Algebra.TensorProduct.map (AlgHom.id K K) (conjugation F E).toAlgHom
          ((g.map (Algebra.TensorProduct.includeRight : E →ₐ[F] K ⊗[F] E).toRingHom).coeff i) := by
  rw [coeff_map, coeff_map, hg i hi, neg_one_pow_mul_one_tmul]
  change (1 : K) ⊗ₜ[F] _ = _ * Algebra.TensorProduct.map _ _ ((1 : K) ⊗ₜ[F] _)
  rw [Algebra.TensorProduct.map_tmul, AlgHom.id_apply, Algebra.TensorProduct.tmul_mul_tmul,
    one_mul]
  rfl

end NormTorus

open NormTorus

/-- The construction of locally embeddable unitary tori of prescribed norm follows from the
local embeddings at almost all places, the regular local unitary solutions, the unitary
Krasner lemma and an auxiliary place forcing irreducibility. -/
def NumberFieldUnitaryNormTorusReductionStatement : Prop :=
  NumberFieldUnitaryAlmostAllEmbeddingStatement.{u} →
    NumberFieldUnitaryRegularLocalStatement.{u} →
      NumberFieldUnitaryLocalRootNeighborhoodStatement.{u} →
        Global.ConjugateReciprocalIrreduciblePlaceStatement.{u} →
          NumberFieldUnitaryNormTorusStatement.{u}

theorem numberFieldUnitaryNormTorusReduction :
    NumberFieldUnitaryNormTorusReductionStatement.{u} := by
  intro hAA hReg hRoot hIrr F E B _ _ _ _ _ _ _ _ _ _ _ _ _ τ hτ z hz
  classical
  obtain ⟨n, hn⟩ : ∃ n, Module.finrank E B = n ^ 2 :=
    ⟨reducedDegree E B, by rw [sq, finrank_eq_reducedDegree_mul_self]⟩
  have hn0 : 0 < n := by
    rcases Nat.eq_zero_or_pos n with h | h
    · have hpos : 0 < Module.finrank E B := Module.finrank_pos
      rw [hn, h] at hpos
      exact absurd hpos (by norm_num)
    · exact h
  let b : Module.Basis (Fin 2) F E :=
    Module.finBasisOfFinrankEq F E (Algebra.IsQuadraticExtension.finrank_eq_two F E)
  obtain ⟨S0, hS0⟩ := hAA F E B τ hτ
  choose xv fv hxv hfm hfd hfr hfx hfu hfi using fun v => hReg F E B τ hτ n hn z v (hz v)
  -- `z z̄ = 1`, read off the conjugate-reciprocal polynomial at one place
  have hzc : (z : E) * conjugation F E z = 1 := by
    obtain ⟨w⟩ := (inferInstance : Nonempty (NumberField.InfinitePlace F))
    let v : Global.Place F := Sum.inl w
    have := placeCompletion_nontrivial v
    have h0 := hfr v n le_rfl
    have hn1 : (fv v).coeff n = 1 := (hfd v) ▸ (hfm v).coeff_natDegree
    rw [Nat.sub_self, hn1, map_one, mul_one, neg_one_pow_mul_one_tmul] at h0
    have h1 := hfr v 0 (Nat.zero_le _)
    rw [Nat.sub_zero, hn1, h0, Algebra.TensorProduct.map_tmul, AlgHom.id_apply,
      neg_one_pow_mul_one_tmul, Algebra.TensorProduct.tmul_mul_tmul, one_mul] at h1
    have h2 : (1 : Global.placeCompletion F v) ⊗ₜ[F] (1 : E) =
        (1 : Global.placeCompletion F v) ⊗ₜ[F]
          ((-1) ^ n * (z : E) * conjugation F E ((-1) ^ n * (z : E))) := by
      rw [← Algebra.TensorProduct.one_def]
      exact h1
    have h3 : (1 : E) = (-1) ^ n * (z : E) * conjugation F E ((-1) ^ n * (z : E)) :=
      one_tmul_injective (Global.placeCompletion F v) b h2
    rw [map_mul, conj_neg_one_pow] at h3
    have hsq : ((-1 : E) ^ n) ^ 2 = 1 := by
      rw [← pow_mul, mul_comm, pow_mul, neg_one_sq, one_pow]
    linear_combination (-((z : E) * conjugation F E z)) * hsq - h3
  obtain ⟨v1, hv1, f1, U1, hf1m, hf1d, hf1r, hU1o, hf1U, hU1⟩ := hIrr F E z hzc n hn0 b S0
  let Q : Global.Place F → E[X] → Prop := fun v g =>
    (v ∈ S0 → ∃ y : Global.placeCompletion F v ⊗[F] B,
      y * τ.baseChange (Global.placeCompletion F v) y = 1 ∧
      g.eval₂ (incl (Global.placeCompletion F v)) y = 0 ∧
      ∀ c : Fin n → Global.placeCompletion F v ⊗[F] E,
        ∑ i, Algebra.TensorProduct.map
            (AlgHom.id (Global.placeCompletion F v) (Global.placeCompletion F v))
            (IsScalarTower.toAlgHom F E B) (c i) * y ^ (i : ℕ) = 0 → c = 0) ∧
    (v = v1 → Irreducible g)
  obtain ⟨g, hgm, hgd, hgr, hgQ⟩ :=
    exists_conjRecip_of_local (z : E) hzc n hn0 b (insert v1 S0) Q (by
      intro v hv
      by_cases hvS : v ∈ S0
      · obtain ⟨U, hUo, hfU, hUg⟩ := hRoot F E B τ hτ n hn z v b (xv v) (fv v) (hxv v)
          (hfm v) (hfd v) (hfr v) (hfx v) (hfu v) (hfi v)
        refine ⟨fv v, U, hfm v, hfd v, hfr v, hUo, hfU, fun g hm hd hr hc => ⟨fun _ => ?_,
          fun hvv => absurd (hvv ▸ hvS) hv1⟩⟩
        have := placeCompletion_nontrivial v
        let ι := (Algebra.TensorProduct.includeRight :
          E →ₐ[F] Global.placeCompletion F v ⊗[F] E).toRingHom
        have hι : Function.Injective ι := one_tmul_injective (Global.placeCompletion F v) b
        obtain ⟨y, hy1, hy2, hy3⟩ := hUg (g.map ι) (hm.map ι)
          ((natDegree_map_eq_of_injective hι g).trans hd)
          (conjRecip_map (Global.placeCompletion F v) hr)
          (by simp only [coeff_map]; exact hc)
        refine ⟨y, hy1, ?_, hy3⟩
        rw [eval₂_map] at hy2
        rw [incl_eq_map_comp]
        exact hy2
      · have hvv : v = v1 := (Finset.mem_insert.mp hv).resolve_right hvS
        subst hvv
        exact ⟨f1, U1, hf1m, hf1d, hf1r, hU1o, hf1U, fun g hm hd hr hc =>
          ⟨fun h => absurd h hvS, fun _ => hU1 g hm hd hr hc⟩⟩)
  have : Fact (Irreducible g) := ⟨(hgQ v1 (Finset.mem_insert_self _ _)).2 rfl⟩
  subst hgd
  have hz0 : (z : E) ≠ 0 := z.ne_zero
  have : FiniteDimensional E (AdjoinRoot g) := (AdjoinRoot.powerBasis' hgm).finite
  have hdim : Module.finrank E B = Module.finrank E (AdjoinRoot g) ^ 2 := by
    rw [hn, finrank_adjoinRoot hgm rfl]
  refine ⟨AdjoinRoot g, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    involution hgm rfl hgr hz0, involution_algebraMap hgm rfl hgr hz0, hdim,
    ⟨AdjoinRoot.root g, root_mul_involution_root hgm rfl hgr hz0, norm_root hgm rfl hgr⟩,
    fun v => ?_⟩
  by_cases hv : v ∈ S0
  · obtain ⟨y, hy1, hy2, hy3⟩ := (hgQ v (Finset.mem_insert_of_mem hv)).1 hv
    exact ⟨embedding y hy2, embedding_injective y hy2 hgm b hy3,
      embedding_one_tmul_algebraMap y hy2, embedding_involution hgm rfl hgr hz0 τ hτ y hy2 hy1⟩
  · have key := hS0 v hv (AdjoinRoot g) (involution hgm rfl hgr hz0)
      (involution_algebraMap hgm rfl hgr hz0)
    exact key hdim

end Langlands.CentralSimple
