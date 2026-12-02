import Langlands.GroupScheme.IntegralModel.CongruenceLieFunctorialityProof
import Langlands.GroupScheme.IntegralModel.CongruenceLieSurjectivityProof
import Langlands.GroupScheme.IntegralModel.LieLatticeReduction

/-! # Lie-lattice depth gain from a level-one commutator bound

Over a Henselian discrete valuation ring `R`, let `M` and `N` be smooth models of `G`, let
`f : G ⟶ G` extend to an endomorphism of `M`, and let the identity of `G` extend to `N → M`.
If `f(g) g⁻¹` lies in the first congruence subgroup of `N` for every `g` in the first congruence
subgroup of `M`, and `𝔪 Lie(M) ⊆ Lie(N)`, then `df(X) - X ∈ Lie(N)` for every `X ∈ Lie(M)`.
The proof compares the congruence–Lie classes (KP Proposition A.5.19(3)) at the levels `1 ≤ 2`.
-/

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 600000
set_option synthInstance.maxHeartbeats 100000

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Pointwise

namespace Langlands.GroupScheme.IntegralModel

variable {R K : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
  [HenselianLocalRing R] [Field K] [Algebra R K] [IsFractionRing R K]
  {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]

/-- In the generic Lie algebra, multiplication by a uniformizer `ϖ` cancels against `𝔪 • V`:
if `ϖ • Z ∈ 𝔪 • V` then `Z ∈ V`. -/
theorem GenericLie.mem_of_smul_mem_maximalIdeal_smul {ϖ : R} (hϖ : Irreducible ϖ)
    {V : Submodule R (GenericLie R G)} {Z : GenericLie R G}
    (hZ : ϖ • Z ∈ IsLocalRing.maximalIdeal R • V) : Z ∈ V := by
  rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ,
    Submodule.ideal_span_singleton_smul, Submodule.mem_smul_pointwise_iff_exists] at hZ
  obtain ⟨Y, hY, e⟩ := hZ
  have hϖ0 : algebraMap R K ϖ ≠ 0 := by
    rw [Ne, map_eq_zero_iff _ (IsFractionRing.injective R K)]
    exact hϖ.ne_zero
  rw [GenericLie.smul_def (r := ϖ) (X := Y), GenericLie.smul_def (r := ϖ) (X := Z)] at e
  rwa [← smul_right_injective _ hϖ0 e]

/-- **Lie-lattice gain from a level-one commutator bound.** Let `φ : M → M` extend `f`, let
`α : N → M` extend the identity, assume that `f(g) g⁻¹ ∈ N(R)_1` for every `g ∈ M(R)_1` and
that `𝔪 Lie(M) ⊆ Lie(N)`. Then `df(X) - X ∈ Lie(N)` for every `X ∈ Lie(M)`. -/
theorem map_sub_mem_lieLattice_of_congruence {M N : IntegralModel R K G} (hM : M.IsSmooth)
    (hN : N.IsSmooth) {f : G ⟶ G} (φ : M.Hom M f) (α : N.Hom M (𝟙 G))
    (hcomm : ∀ g : M.congruenceSubgroupAt 1,
      rationalPoints.map f g.val * g.val⁻¹ ∈ N.congruenceSubgroupAt 1)
    (hle : IsLocalRing.maximalIdeal R • M.lieLattice ≤ N.lieLattice)
    {X : GenericLie R G} (hX : X ∈ M.lieLattice) :
    GenericLie.map R f X - X ∈ N.lieLattice := by
  obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible R
  have hϖm : ϖ ∈ IsLocalRing.maximalIdeal R := by
    rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).1 hϖ]
    exact Ideal.mem_span_singleton_self ϖ
  have h12 : (1 : ℕ+) ≤ 2 := by decide
  have h22 : ((2 : ℕ+) : ℕ) ≤ 2 * ((1 : ℕ+) : ℕ) := by decide
  have hat1 : ∀ (Q : IntegralModel R K G),
      Q.lieLatticeAt 1 = IsLocalRing.maximalIdeal R • Q.lieLattice := fun Q => by
    change IsLocalRing.maximalIdeal R ^ 1 • Q.lieLattice = _
    rw [pow_one]
  have hat2 : M.lieLatticeAt 2 ≤ IsLocalRing.maximalIdeal R • N.lieLattice := by
    change IsLocalRing.maximalIdeal R ^ 2 • M.lieLattice ≤ _
    rw [pow_two, Submodule.mul_smul]
    exact smul_mono_right _ hle
  have hY : ϖ • X ∈ M.lieLatticeAt 1 := by
    rw [hat1]
    exact Submodule.smul_mem_smul hϖm hX
  have hfX : GenericLie.map R f X ∈ M.lieLattice :=
    φ.map_lieLattice_le (Submodule.mem_map_of_mem hX)
  have hfY : GenericLie.map R f (ϖ • X) ∈ M.lieLatticeAt 1 := by
    rw [map_smul, hat1]
    exact Submodule.smul_mem_smul hϖm hfX
  obtain ⟨g, hg⟩ := M.congruenceLieHom_surjective hM h12 h22
    (Multiplicative.ofAdd (Submodule.Quotient.mk ⟨ϖ • X, hY⟩))
  let k : N.congruenceSubgroupAt 1 := ⟨_, hcomm g⟩
  have hk : α.congruenceSubgroupMap 1 k = φ.congruenceSubgroupMap 1 g * g⁻¹ := by
    apply Subtype.ext
    change rationalPoints.map (𝟙 G) (rationalPoints.map f g.val * g.val⁻¹) =
      rationalPoints.map f g.val * g.val⁻¹
    simp only [rationalPoints.map_apply, Grp.id_hom_hom, Category.comp_id]
  have e1 : M.congruenceLieHom hM h12 h22 (φ.congruenceSubgroupMap 1 g) =
      Multiplicative.ofAdd (φ.congruenceLieQuotientMap 1 2
        (Multiplicative.toAdd (M.congruenceLieHom hM h12 h22 g))) :=
    DFunLike.congr_fun (φ.congruenceLieHom_naturality hM hM h12 h22) g
  have e2 : M.congruenceLieHom hM h12 h22 (α.congruenceSubgroupMap 1 k) =
      Multiplicative.ofAdd (α.congruenceLieQuotientMap 1 2
        (Multiplicative.toAdd (N.congruenceLieHom hN h12 h22 k))) :=
    DFunLike.congr_fun (α.congruenceLieHom_naturality hN hM h12 h22) k
  obtain ⟨W, hW⟩ := Submodule.Quotient.mk_surjective _
    (Multiplicative.toAdd (N.congruenceLieHom hN h12 h22 k))
  have hNM : N.lieLattice ≤ M.lieLattice := fun Z hZ => by
    have hZ' := α.map_lieLattice_le (Submodule.mem_map_of_mem (f := GenericLie.map R (𝟙 G)) hZ)
    rwa [GenericLie.map_id] at hZ'
  have hWM : (W : GenericLie R G) ∈ M.lieLatticeAt 1 :=
    smul_mono_right _ hNM W.property
  have hφY : φ.congruenceLieQuotientMap 1 2 (Submodule.Quotient.mk ⟨ϖ • X, hY⟩) =
      Submodule.Quotient.mk ⟨GenericLie.map R f (ϖ • X), hfY⟩ := rfl
  have hαW : α.congruenceLieQuotientMap 1 2 (Submodule.Quotient.mk W) =
      Submodule.Quotient.mk ⟨(W : GenericLie R G), hWM⟩ := by
    change Submodule.Quotient.mk _ = _
    congr 1
  rw [hk, map_mul, map_inv, e1, hg, ← hW] at e2
  have e3 := congrArg Multiplicative.toAdd e2
  rw [toAdd_mul, toAdd_inv, toAdd_ofAdd, toAdd_ofAdd, toAdd_ofAdd, hφY, hαW,
    ← sub_eq_add_neg, ← Submodule.Quotient.mk_sub, Submodule.Quotient.eq,
    Submodule.mem_comap] at e3
  have hdiff : GenericLie.map R f (ϖ • X) - ϖ • X - W ∈ M.lieLatticeAt 2 := e3
  have hW1 : (W : GenericLie R G) ∈ IsLocalRing.maximalIdeal R • N.lieLattice := by
    rw [← hat1]
    exact W.property
  apply GenericLie.mem_of_smul_mem_maximalIdeal_smul hϖ
  have hsum : ϖ • (GenericLie.map R f X - X) =
      (GenericLie.map R f (ϖ • X) - ϖ • X - W) + W := by
    rw [map_smul, smul_sub]
    abel
  rw [hsum]
  exact add_mem (hat2 hdiff) hW1

end Langlands.GroupScheme.IntegralModel
