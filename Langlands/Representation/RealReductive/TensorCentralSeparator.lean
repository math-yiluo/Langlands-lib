import Langlands.Algebra.HarishChandra.CartanModuleWeights
import Langlands.Algebra.HarishChandra.HighestWeightParameterCharacter
import Langlands.Representation.RealReductive.HighestWeightTensorIdentity
import Langlands.Representation.RealReductive.GeneralizedCentralCharacterDecomposition

/-! # A central element with image in a specified tensor block -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

open Langlands.Algebra.HarishChandra UniversalEnvelopingAlgebra _root_.Polynomial
open scoped TensorProduct

variable {L V F I : Type*} [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup F] [Module ℂ F] [Fintype I]

local notation "U" => UniversalEnvelopingAlgebra ℂ L
local notation "Z" => Subalgebra.center ℂ U

private theorem exists_separator (χ : I → Z →ₐ[ℂ] ℂ) (ψ : Z →ₐ[ℂ] ℂ) :
    ∃ z : Z, ψ z ≠ 0 ∧ ∀ i, χ i ≠ ψ → χ i z = 0 := by
  classical
  have hex (i : I) : ∃ c : Z, ψ c ≠ 0 ∧ (χ i ≠ ψ → χ i c = 0) := by
    by_cases h : χ i = ψ
    · exact ⟨1, by simp, fun hn => False.elim (hn h)⟩
    obtain ⟨a, ha⟩ : ∃ a : Z, χ i a ≠ ψ a := by
      by_contra! he
      exact h (AlgHom.ext he)
    exact ⟨a - algebraMap ℂ Z (χ i a), by simpa using sub_ne_zero.mpr ha.symm, by simp⟩
  choose c hc hzero using hex
  refine ⟨∏ i, c i, ?_, ?_⟩
  · rw [map_prod]
    exact Finset.prod_ne_zero_iff.mpr fun i _ => hc i
  · intro i hi
    rw [map_prod]
    exact Finset.prod_eq_zero (Finset.mem_univ i) (hzero i hi)

/-- For a tensor product with scalar central action on the first factor and a
finite weight basis on the second, a central element nonzero at `ψ` maps the
whole tensor product into the generalized `ψ` block. -/
theorem exists_tensorCentralSeparator [FiniteDimensional ℂ L]
    {H : LieSubalgebra ℂ L} {Y : H} (B : WeightBasis H) (hC : IsSplitCartan H)
    (hY : IsRealRegular H Y) (d : L →ₗ⁅ℂ⁆ Module.End ℂ V) (D : L →ₗ⁅ℂ⁆ Module.End ℂ F)
    (Λ : H →ₗ[ℂ] ℂ) (hΛ : ∀ (c : Z) (v : V),
      lift ℂ d c.val v = highestWeightParameterCharacter hC Λ c • v)
    (b : Module.Basis I ℂ F) (η : I → H →ₗ[ℂ] ℂ)
    (hb : ∀ i (h : H), D h (b i) = η i h • b i)
    (hfin : ∀ v, FiniteDimensional ℂ (envelopingCenterOrbitSpan (tensorLieAction d D) v))
    (ψ : Z →ₐ[ℂ] ℂ) :
    ∃ z : Z, ψ z ≠ 0 ∧ ∀ v, lift ℂ (tensorLieAction d D) z.val v ∈
      generalizedEigenspace (tensorLieAction d D) ψ := by
  classical
  obtain ⟨A⟩ := hC.nonempty_sortedWeightBasis hY
  let ν := Λ - B.rho Y
  have hc : ∀ (c : Z) (v : V), lift ℂ d c.val v = A.highestWeightCharacter hC.isLieAbelian ν c • v := by
    intro c v
    rw [hΛ, highestWeightParameterCharacter_eq_verma hC hY B,
      A.highestWeightCharacter_eq_vermaCentralCharacter hC hY]
  have hη := exists_perm_weightBasis b η hb hC
  let χ (i : I) := A.highestWeightCharacter hC.isLieAbelian (ν + η i)
  obtain ⟨z, hz, hzero⟩ := exists_separator χ ψ
  have hsep : ∀ γ : Z →ₐ[ℂ] ℂ, generalizedEigenspace (tensorLieAction d D) γ ≠ ⊥ →
      γ z = ψ z → γ = ψ := by
    intro γ hγ he
    obtain ⟨i, rfl⟩ := exists_eq_highestWeightCharacter_of_tensor_of_centralAction A hC hY
      d D ν hc b η hb hη γ hγ
    exact by_contra fun hn => hz (he.symm.trans (hzero i hn))
  let T := lift ℂ (tensorLieAction d D) z.val
  let n := Fintype.card I
  have han := aeval_prod_sub_highestWeightCharacter_eq_zero_of_centralAction A hC hY
    d D ν hc b η hb hη z
  change aeval T (∏ i, (X - C (χ i z))) = 0 at han
  have hd : (∏ i, (X - C (χ i z))) ∣ (X - C (ψ z)) ^ n * X ^ n := by
    have he : (X - C (ψ z)) ^ n * X ^ n = ∏ _i : I, ((X - C (ψ z)) * X) := by
      rw [Finset.prod_const, Finset.card_univ, mul_pow]
    rw [he]
    apply Finset.prod_dvd_prod_of_dvd
    intro i _
    by_cases hi : χ i = ψ
    · rw [hi]; exact dvd_mul_right _ _
    · rw [hzero i hi, C_0, sub_zero]; exact dvd_mul_left _ _
  obtain ⟨p, hp⟩ := hd
  have hk := congrArg (aeval T) hp
  rw [map_mul, map_pow, map_sub, aeval_X, aeval_C, map_pow, aeval_X, map_mul, han, zero_mul,
    Algebra.algebraMap_eq_smul_one] at hk
  refine ⟨z ^ n, by rw [map_pow]; exact pow_ne_zero _ hz, fun v => ?_⟩
  rw [← maxGenEigenspace_center_eq_generalizedEigenspace _ hfin z ψ hsep]
  apply (T.mem_maxGenEigenspace (ψ z) _).mpr
  refine ⟨n, ?_⟩
  change ((T - ψ z • 1) ^ n) (lift ℂ (tensorLieAction d D) (z.val ^ n) v) = 0
  rw [map_pow, ← Module.End.mul_apply, hk, LinearMap.zero_apply]

end Langlands.RealReductive
