import Langlands.AbelianScheme.NodeRingTruncation

/-! # Completions of local rings at nodes under extension of the base field -/

noncomputable section

universe u

open IsLocalRing Langlands.RingTheory
open scoped TensorProduct

namespace Langlands.AbelianScheme

section Residue

variable {F R : Type*} [Field F] [CommRing R] [Algebra F R]

/-- A proper ideal modulo which every element is congruent to a scalar is maximal. -/
lemma isMaximal_of_forall_sub_algebraMap_mem {I : Ideal R} (hI : I ≠ ⊤)
    (h : ∀ x : R, ∃ c : F, x - algebraMap F R c ∈ I) : I.IsMaximal := by
  refine ⟨⟨hI, fun J hIJ ↦ ?_⟩⟩
  obtain ⟨x, hxJ, hxI⟩ := IsConcreteLE.exists_of_lt hIJ
  obtain ⟨c, hc⟩ := h x
  have hc0 : c ≠ 0 := by
    rintro rfl
    simp only [map_zero, sub_zero] at hc
    exact hxI hc
  have hcJ : algebraMap F R c ∈ J := by
    have := J.sub_mem hxJ (hIJ.le hc)
    simpa using this
  rw [Ideal.eq_top_iff_one]
  have : algebraMap F R c⁻¹ * algebraMap F R c = 1 := by
    rw [← map_mul, inv_mul_cancel₀ hc0, map_one]
  rw [← this]
  exact J.mul_mem_left _ hcJ

/-- A prime ideal containing an ideal modulo which every element is congruent to a scalar is
equal to it. -/
lemma eq_of_le_of_forall_sub_algebraMap_mem {I q : Ideal R} [q.IsPrime] (hIq : I ≤ q)
    (h : ∀ x : R, ∃ c : F, x - algebraMap F R c ∈ I) : q = I := by
  refine le_antisymm (fun x hx ↦ ?_) hIq
  obtain ⟨c, hc⟩ := h x
  by_cases hc0 : c = 0
  · simpa [hc0] using hc
  · exfalso
    have hcq : algebraMap F R c ∈ q := by
      have := q.sub_mem hx (hIq hc)
      simpa using this
    exact Ideal.IsPrime.ne_top ‹_› (Ideal.eq_top_of_isUnit_mem _ hcq
      ((isUnit_iff_ne_zero.mpr hc0).map (algebraMap F R)))

end Residue

section TensorResidue

variable {K : Type*} (k : Type*) [Field K] [Field k] [Algebra K k]
  {A : Type*} [CommRing A] [Algebra K A]

/-- If every element of `A` is congruent to a scalar modulo `p`, every element of `k ⊗[K] A`
is congruent to a scalar modulo the extension of `p`. -/
lemma tensor_forall_sub_algebraMap_mem {p : Ideal A}
    (h : ∀ a : A, ∃ c : K, a - algebraMap K A c ∈ p) (x : k ⊗[K] A) :
    ∃ c : k, x - algebraMap k (k ⊗[K] A) c ∈
      p.map (Algebra.TensorProduct.includeRight : A →ₐ[K] k ⊗[K] A) := by
  induction x using TensorProduct.inductionOn with
  | tmul c a =>
    obtain ⟨t, ht⟩ := h a
    refine ⟨c * algebraMap K k t, ?_⟩
    have key : c ⊗ₜ[K] algebraMap K A t = (c * algebraMap K k t) ⊗ₜ[K] (1 : A) := by
      rw [Algebra.algebraMap_eq_smul_one, ← TensorProduct.smul_tmul, Algebra.smul_def,
        mul_comm (algebraMap K k t) c]
    have h1 : c ⊗ₜ[K] a - algebraMap k (k ⊗[K] A) (c * algebraMap K k t) =
        (c ⊗ₜ[K] (1 : A)) * Algebra.TensorProduct.includeRight (a - algebraMap K A t) := by
      rw [Algebra.TensorProduct.includeRight_apply, Algebra.TensorProduct.tmul_mul_tmul,
        mul_one, one_mul, TensorProduct.tmul_sub, key, Algebra.TensorProduct.algebraMap_apply,
        Algebra.algebraMap_self, RingHom.id_apply]
    rw [h1]
    exact Ideal.mul_mem_left _ _ (Ideal.mem_map_of_mem _ ht)
  | add x y hx hy =>
    obtain ⟨c, hc⟩ := hx
    obtain ⟨d, hd⟩ := hy
    refine ⟨c + d, ?_⟩
    have e : x + y - algebraMap k (k ⊗[K] A) (c + d) =
        (x - algebraMap k (k ⊗[K] A) c) + (y - algebraMap k (k ⊗[K] A) d) := by
      rw [map_add]
      abel
    rw [e]
    exact Ideal.add_mem _ hc hd

end TensorResidue

/-- An algebra isomorphism of local rings carries the maximal ideal onto the maximal ideal. -/
lemma map_maximalIdeal_algEquiv {T R S : Type*} [CommRing T] [CommRing R] [CommRing S]
    [IsLocalRing R] [IsLocalRing S] [Algebra T R] [Algebra T S] (e : R ≃ₐ[T] S) :
    (maximalIdeal R).map e = maximalIdeal S := by
  ext x
  change x ∈ (maximalIdeal R).map (e.toRingEquiv : R →+* S) ↔ _
  rw [Ideal.map_comap_of_equiv, Ideal.mem_comap, IsLocalRing.mem_maximalIdeal,
    IsLocalRing.mem_maximalIdeal, mem_nonunits_iff, mem_nonunits_iff]
  exact not_congr (isUnit_map_iff e.toRingEquiv.symm x)

section Main

variable (K k : Type u) [Field K] [Field k] [Algebra K k]
  {A : Type*} [CommRing A] [Algebra K A] (p : Ideal A) [p.IsPrime]
  (Aₚ : Type*) [CommRing Aₚ] [IsLocalRing Aₚ] [IsNoetherianRing Aₚ] [Algebra A Aₚ]
  [IsLocalization.AtPrime Aₚ p] [Algebra K Aₚ] [IsScalarTower K A Aₚ]

/-- Let `Aₚ` be the localization of a `K`-algebra `A` at a prime `p`, noetherian, whose
completion is isomorphic to `K[[u, v]]/(uv)` as a `K`-algebra, and let `q` be a prime of
`k ⊗[K] A` over `p`, for a field extension `k` of `K`. Then the completion of the localization
of `k ⊗[K] A` at `q` is isomorphic to `k[[u, v]]/(uv)` as a `k`-algebra. -/
theorem nonempty_adicCompletion_baseChange_nodeRing
    (e : AdicCompletion (maximalIdeal Aₚ) Aₚ ≃ₐ[K] NodeRing K)
    (q : Ideal (k ⊗[K] A)) [q.IsPrime]
    (hq : q.comap (Algebra.TensorProduct.includeRight : A →ₐ[K] k ⊗[K] A) = p)
    (Bq : Type*) [CommRing Bq] [IsLocalRing Bq] [Algebra (k ⊗[K] A) Bq]
    [IsLocalization.AtPrime Bq q] [Algebra k Bq] [IsScalarTower k (k ⊗[K] A) Bq] :
    Nonempty (AdicCompletion (maximalIdeal Bq) Bq ≃ₐ[k] NodeRing k) := by
  let φ₁ : QuotientPowEquiv K (maximalIdeal Aₚ) (nodePolynomialIdeal K) :=
    (QuotientPowEquiv.ofAdicCompletion (R := K) Aₚ).trans
      ((QuotientPowEquiv.ofAlgEquivOfMapEq e _ _ (map_maximalIdeal_algEquiv e)).trans
        (nodeMaximalQuotientPowEquiv K).symm)
  have hR1 : ∀ y : Aₚ, ∃ t : K, y - algebraMap K Aₚ t ∈ maximalIdeal Aₚ := by
    intro y
    obtain ⟨t, ht⟩ :=
      algebraMap_nodePolynomial_surjective K (φ₁.equiv 1 (Ideal.Quotient.mk _ y))
    refine ⟨t, ?_⟩
    have h2 : Ideal.Quotient.mk (maximalIdeal Aₚ ^ 1) y = algebraMap K _ t := by
      apply (φ₁.equiv 1).injective
      rw [AlgEquiv.commutes, ht]
    rw [← Ideal.Quotient.mk_algebraMap, Ideal.Quotient.eq, pow_one] at h2
    exact h2
  have hR2 : ∀ a : A, ∃ t : K, a - algebraMap K A t ∈ p := by
    intro a
    obtain ⟨t, ht⟩ := hR1 (algebraMap A Aₚ a)
    refine ⟨t, ?_⟩
    rw [← IsLocalization.AtPrime.to_map_mem_maximal_iff Aₚ p _ inferInstance, map_sub,
      ← IsScalarTower.algebraMap_apply]
    exact ht
  have hp : p.IsMaximal :=
    isMaximal_of_forall_sub_algebraMap_mem (F := K) (Ideal.IsPrime.ne_top ‹_›) hR2
  have hR4 := tensor_forall_sub_algebraMap_mem k hR2
  have hqe : q = p.map (Algebra.TensorProduct.includeRight : A →ₐ[K] k ⊗[K] A) :=
    eq_of_le_of_forall_sub_algebraMap_mem (F := k) (Ideal.map_le_iff_le_comap.mpr hq.ge) hR4
  have hqm : q.IsMaximal := by
    have hne : p.map (Algebra.TensorProduct.includeRight : A →ₐ[K] k ⊗[K] A) ≠ ⊤ :=
      hqe ▸ Ideal.IsPrime.ne_top ‹_›
    rw [hqe]
    exact isMaximal_of_forall_sub_algebraMap_mem (F := k) hne hR4
  let φK : QuotientPowEquiv K p (nodePolynomialIdeal K) :=
    (QuotientPowEquiv.ofLocalization (R := K) p Aₚ).trans φ₁
  let ψ : QuotientPowEquiv k (maximalIdeal Bq) (maximalIdeal (NodeRing k)) :=
    (QuotientPowEquiv.ofLocalization (R := k) q Bq).symm.trans
      ((QuotientPowEquiv.ofEq hqe).trans
        ((QuotientPowEquiv.baseChange k φK).trans
          ((nodePolynomialTensorQuotientPowEquiv K k).trans (nodeMaximalQuotientPowEquiv k))))
  exact ⟨ψ.completeEquiv⟩

end Main

end Langlands.AbelianScheme
