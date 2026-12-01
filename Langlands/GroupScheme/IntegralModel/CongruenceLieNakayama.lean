import Langlands.GroupScheme.IntegralModel.CongruenceLieStatements
import Langlands.GroupScheme.IntegralModel.CongruenceLieSurjectivityProof
import Mathlib.RingTheory.Nakayama

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise

namespace Langlands.GroupScheme.IntegralModel

section Image

variable {R K : Type u} [CommRing R] [IsDomain R] [Field K]
  [Algebra R K] [IsFractionRing R K] [IsLocalRing R]
  {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]

/-- The image of `𝔪ⁿ V ∩ 𝔪ⁿ Lie(M)` in the Lie-lattice quotient `𝔪ⁿ Lie(M) / 𝔪ᵐ Lie(M)`, for
an `R`-submodule `V` of the generic Lie algebra. -/
def congruenceLieImage (M : IntegralModel R K G) (V : Submodule R (GenericLie R G))
    (n m : ℕ+) : Submodule R (M.congruenceLieQuotient n m) :=
  (((IsLocalRing.maximalIdeal R) ^ (n : ℕ) • V).comap (M.lieLatticeAt n).subtype).map
    (Submodule.mkQ _)

/-- If the differential of `f` carries `Lie(N)` into `V`, the differential of a homomorphism of
models `N → M` over `f` carries the Lie-lattice quotients of `N` into the image of `𝔪ⁿ V`. -/
theorem Hom.congruenceLieQuotientMap_mem {H : GroupScheme (Spec (CommRingCat.of K))}
    [IsAffineHom H.X.hom] {N : IntegralModel R K H} {M : IntegralModel R K G} {f : H ⟶ G}
    (φ : N.Hom M f) {V : Submodule R (GenericLie R G)}
    (hV : N.lieLattice.map (GenericLie.map R f) ≤ V) (n m : ℕ+)
    (q : N.congruenceLieQuotient n m) :
    φ.congruenceLieQuotientMap n m q ∈ M.congruenceLieImage V n m := by
  induction q using Submodule.Quotient.induction_on with
  | H Y =>
    have hY : GenericLie.map R f Y.val ∈
        (IsLocalRing.maximalIdeal R) ^ (n : ℕ) • N.lieLattice.map (GenericLie.map R f) := by
      rw [← Submodule.map_smul'']
      exact Submodule.mem_map_of_mem Y.property
    refine ⟨⟨GenericLie.map R f Y.val, smul_mono_right _ φ.map_lieLattice_le hY⟩, ?_, rfl⟩
    exact smul_mono_right _ hV hY

end Image

section Nakayama

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [HenselianLocalRing R] [Field K] [Algebra R K] [IsFractionRing R K]
  {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]
  (M : IntegralModel R K G)

/-- **Nakayama's lemma for the congruence–Lie map.** Let `M` be a smooth model over a Henselian
discrete valuation ring, `V` a submodule of the generic Lie algebra and `n < m ≤ 2n`. If the
congruence–Lie homomorphism `M(R)_n → 𝔪ⁿ Lie(M) / 𝔪ᵐ Lie(M)` takes values in the image of
`𝔪ⁿ V`, then `Lie(M) ⊆ V`. -/
theorem lieLattice_le_of_congruenceLieHom_mem (hM : M.IsSmooth)
    (V : Submodule R (GenericLie R G)) {n m : ℕ+} (h : n ≤ m) (hm : (m : ℕ) ≤ 2 * (n : ℕ))
    (hnm : n < m)
    (hV : ∀ g, Multiplicative.toAdd (M.congruenceLieHom hM h hm g) ∈
      M.congruenceLieImage V n m) :
    M.lieLattice ≤ V := by
  set 𝔪 := IsLocalRing.maximalIdeal R
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have h𝔪 : 𝔪 = Ideal.span {ϖ} := (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ
  have hpow : ∀ (k : ℕ) (N : Submodule R (GenericLie R G)), 𝔪 ^ k • N = ϖ ^ k • N := by
    intro k N
    rw [h𝔪, Ideal.span_singleton_pow, Submodule.ideal_span_singleton_smul]
  -- Step 1: `𝔪ⁿ Lie(M) ⊆ 𝔪ⁿ V + 𝔪ᵐ Lie(M)`.
  have hstep1 : M.lieLatticeAt n ≤ 𝔪 ^ (n : ℕ) • V ⊔ M.lieLatticeAt m := by
    intro X hX
    obtain ⟨g, hg⟩ := M.congruenceLieHom_surjective hM h hm
      (Multiplicative.ofAdd (Submodule.Quotient.mk ⟨X, hX⟩))
    have hmem := hV g
    rw [hg, toAdd_ofAdd] at hmem
    obtain ⟨Y, hY, hYX⟩ := Submodule.mem_map.1 hmem
    have hdiff := (Submodule.Quotient.eq _).1 hYX
    rw [Submodule.mem_comap] at hY hdiff
    rw [Submodule.mem_sup]
    refine ⟨Y.val, hY, X - Y.val, ?_, by abel⟩
    have := Submodule.neg_mem _ hdiff
    simpa only [map_sub, Submodule.subtype_apply, neg_sub] using this
  -- Step 2: cancel `ϖⁿ`: `Lie(M) ⊆ V + 𝔪 Lie(M)`.
  have hϖ0 : algebraMap R K ϖ ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective R K)]
    exact hϖ.ne_zero
  have hcancel : ∀ (k : ℕ) (A B : GenericLie R G), ϖ ^ k • A = ϖ ^ k • B → A = B := by
    intro k A B hAB
    rw [GenericLie.smul_def (r := ϖ ^ k) (X := A), GenericLie.smul_def (r := ϖ ^ k) (X := B),
      map_pow] at hAB
    exact smul_right_injective _ (pow_ne_zero k hϖ0) hAB
  have hstep2 : M.lieLattice ≤ V ⊔ 𝔪 • M.lieLattice := by
    intro X hX
    have hX' : ϖ ^ (n : ℕ) • X ∈ M.lieLatticeAt n := by
      change _ ∈ 𝔪 ^ (n : ℕ) • M.lieLattice
      rw [hpow]
      exact Submodule.smul_mem_pointwise_smul _ _ _ hX
    obtain ⟨A, hA, B, hB, hAB⟩ := Submodule.mem_sup.1 (hstep1 hX')
    rw [hpow, Submodule.mem_smul_pointwise_iff_exists] at hA
    obtain ⟨Y, hY, rfl⟩ := hA
    have hB' : B ∈ 𝔪 ^ ((n : ℕ) + 1) • M.lieLattice :=
      Submodule.smul_mono_left (Ideal.pow_le_pow_right (show (n : ℕ) + 1 ≤ (m : ℕ) from hnm))
        hB
    rw [hpow, Submodule.mem_smul_pointwise_iff_exists] at hB'
    obtain ⟨Z, hZ, rfl⟩ := hB'
    have hXYZ : X = Y + ϖ • Z := by
      apply hcancel (n : ℕ)
      rw [smul_add, smul_smul, ← pow_succ, hAB]
    rw [hXYZ]
    refine Submodule.add_mem_sup hY ?_
    exact Submodule.smul_mem_smul (by rw [h𝔪]; exact Ideal.mem_span_singleton_self ϖ) hZ
  -- Step 3: Nakayama.
  exact Submodule.le_of_le_smul_of_le_jacobson_bot (IntegralModel.lieLattice_isLattice hM).fg
    (IsLocalRing.maximalIdeal_le_jacobson _) hstep2

end Nakayama

end Langlands.GroupScheme.IntegralModel
