import Langlands.Algebra.HarishChandra.CartanModuleWeights
import Langlands.Algebra.HarishChandra.VermaCharacter
import Langlands.Representation.RealReductive.TensoringFunctor

/-! # Cartan weights of Borel coinvariants under tensoring -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

open Langlands.Algebra.HarishChandra LieModule UniversalEnvelopingAlgebra
open scoped TensorProduct

variable {L V F I : Type*} [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup V] [Module ℂ V] [AddCommGroup F] [Module ℂ F]
  {H : LieSubalgebra ℂ L}

/-- The functional factors through positive-root coinvariants and has scalar
Cartan action by precomposition. The weight is unnormalized. -/
structure IsCoinvariantWeight (d : L →ₗ⁅ℂ⁆ Module.End ℂ V) (Y : H) (ξ : H →ₗ[ℂ] ℂ)
    (q : Module.Dual ℂ V) : Prop where
  ne : q ≠ 0
  pos : ∀ E ∈ positiveRootSubmodule H Y, ∀ x, q (d E x) = 0
  cartan : ∀ (h : H) (x : V), q (d (h : L) x) = ξ h * q x

namespace IsCoinvariantWeight

variable {d : L →ₗ⁅ℂ⁆ Module.End ℂ V} {dF : L →ₗ⁅ℂ⁆ Module.End ℂ F}
  {Y : H} {ξ : H →ₗ[ℂ] ℂ}

private theorem coord_zero_of_lower (b : Module.Basis I ℂ F) (η : I → H →ₗ[ℂ] ℂ)
    (hb : ∀ i (h : H), dF (h : L) (b i) = η i h • b i)
    {i j : I} (hji : (η j Y).re ≤ (η i Y).re)
    {α : H → ℂ} (hα : 0 < (α Y).re) {E : L} (hE : E ∈ weightSpace L α) :
    b.coord j (dF E (b i)) = 0 := by
  classical
  have hbr : ⁅(Y : L), E⁆ = α Y • E := (mem_weightSpace _ _).mp hE Y
  have he := LinearMap.congr_fun (dF.map_lie (Y : L) E) (b i)
  change dF ⁅(Y : L), E⁆ (b i) = dF (Y : L) (dF E (b i)) - dF E (dF (Y : L) (b i)) at he
  rw [hbr, map_smul, LinearMap.smul_apply, hb, map_smul] at he
  have hcoord : (b.coord j).comp (dF (Y : L)) = η j Y • b.coord j := by
    apply b.ext
    intro k
    rw [LinearMap.comp_apply, hb, map_smul, LinearMap.smul_apply]
    by_cases hk : k = j
    · subst k
      rfl
    · simp [Module.Basis.coord_apply, hk]
  have he' := congrArg (b.coord j) he
  rw [map_sub, ← LinearMap.comp_apply, hcoord, LinearMap.smul_apply,
    map_smul, map_smul, ← sub_smul] at he'
  by_contra hn
  have h := mul_right_cancel₀ hn he'
  have hre := congrArg Complex.re h
  rw [Complex.sub_re] at hre
  exact (not_lt_of_ge hji) (sub_pos.mp (hre ▸ hα))

/-- Extract a nonzero component at a maximal weight in the support of the
functional on the finite factor. -/
theorem exists_sub_weight [Fintype I] (b : Module.Basis I ℂ F) (η : I → H →ₗ[ℂ] ℂ)
    (hb : ∀ i (h : H), dF (h : L) (b i) = η i h • b i)
    {q : Module.Dual ℂ (V ⊗[ℂ] F)} (hq : IsCoinvariantWeight (tensorLieAction d dF) Y ξ q) :
    ∃ (i : I) (p : Module.Dual ℂ V), IsCoinvariantWeight d Y (ξ - η i) p := by
  classical
  let p := (TensorProduct.curry q).flip
  let S := Finset.univ.filter fun i => p (b i) ≠ 0
  have hS : S.Nonempty := by
    by_contra h
    have hp : p = 0 := by
      apply b.ext
      intro i
      by_contra hi
      exact h ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi⟩⟩
    apply hq.ne
    ext x y
    exact LinearMap.congr_fun (LinearMap.congr_fun hp y) x
  obtain ⟨i, hi, hmax⟩ := S.exists_max_image (fun k => (η k Y).re) hS
  refine ⟨i, p (b i), (Finset.mem_filter.mp hi).2, ?_, ?_⟩
  · have hkill : positiveRootSubmodule H Y ≤
        LinearMap.ker (p ∘ₗ (dF.toLinearMap.flip (b i))) := by
      refine iSup_le fun α => iSup_le fun hα => ?_
      intro E hE
      change p (dF E (b i)) = 0
      rw [← b.sum_repr (dF E (b i)), map_sum]
      apply Finset.sum_eq_zero
      intro j _
      rw [map_smul]
      by_cases hj : p (b j) = 0
      · rw [hj, smul_zero]
      · have hji := hmax j (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hj⟩)
        rw [← Module.Basis.coord_apply, coord_zero_of_lower b η hb hji hα hE, zero_smul]
    intro E hE x
    have hzero : p (dF E (b i)) = 0 := hkill hE
    have he := hq.pos E hE (x ⊗ₜ b i)
    rw [tensorLieAction_tmul, map_add] at he
    change p (b i) (d E x) + p (dF E (b i)) x = 0 at he
    rwa [hzero, LinearMap.zero_apply, add_zero] at he
  · intro h x
    have he := hq.cartan h (x ⊗ₜ b i)
    rw [tensorLieAction_tmul, map_add, hb, TensorProduct.tmul_smul,
      map_smul, smul_eq_mul] at he
    change q (d (h : L) x ⊗ₜ b i) = _ * q (x ⊗ₜ b i)
    rw [LinearMap.sub_apply, sub_mul, eq_sub_iff_add_eq]
    exact he

variable {q : Module.Dual ℂ V}

theorem pullback (hq : IsCoinvariantWeight d Y ξ q) (T : F →ₗ[ℂ] V)
    (hs : Function.Surjective T) (ht : ∀ E x, T (dF E x) = d E (T x)) :
    IsCoinvariantWeight dF Y ξ (q ∘ₗ T) where
  ne := by
    intro h
    apply hq.ne
    ext x
    obtain ⟨y, rfl⟩ := hs x
    exact LinearMap.congr_fun h y
  pos E hE x := by rw [LinearMap.comp_apply, ht, hq.pos E hE]
  cartan h x := by rw [LinearMap.comp_apply, ht, hq.cartan, LinearMap.comp_apply]

variable [FiniteDimensional ℂ L]

local notation "U" => UniversalEnvelopingAlgebra ℂ L
local notation "Z" => Subalgebra.center ℂ U

/-- The right ideal annihilating the functional contains the Verma relations. -/
theorem central (hq : IsCoinvariantWeight d Y ξ q) (hC : IsSplitCartan H)
    (hY : IsRealRegular H Y) (z : Z) (x : V) :
    q (lift ℂ d (z : U) x) = vermaCharacter hC hY ξ z * q x := by
  let J := LinearMap.ker ((Module.Dual.transpose (R := ℂ)).flip q ∘ₗ (lift ℂ d).toLinearMap)
  have hJ : ∀ r : U, r ∈ J ↔ ∀ y, q (lift ℂ d r y) = 0 := by
    intro r
    change (q ∘ₗ lift ℂ d r = 0) ↔ _
    exact ⟨fun h y => LinearMap.congr_fun h y, fun h => LinearMap.ext h⟩
  have hr : ∀ r ∈ J, ∀ s, r * s ∈ J := by
    intro r h s
    rw [hJ] at h ⊢
    intro y
    rw [map_mul, Module.End.mul_apply, h]
  have hv := mul_mem_of_mem_vermaIdeal Y ξ J hr 1 (fun E hE => ?_) (fun h => ?_)
    (sub_vermaCharacter_mem hC hY ξ z)
  · rw [one_mul, hJ] at hv
    have ht := hv x
    rw [map_sub, AlgHom.commutes, LinearMap.sub_apply, map_sub, sub_eq_zero] at ht
    simpa using ht
  · rw [one_mul, hJ, lift_ι_apply]
    exact hq.pos E hE
  · rw [one_mul, hJ, map_sub, lift_ι_apply, AlgHom.commutes]
    intro y
    rw [LinearMap.sub_apply, map_sub, hq.cartan]
    simp

/-- A generalized central character is already determined by a single
coinvariant weight. -/
theorem vermaCharacter_eq_of_generalized (hq : IsCoinvariantWeight d Y ξ q)
    (hC : IsSplitCartan H) (hY : IsRealRegular H Y) (χ : Z → ℂ)
    (hχ : ∀ x, x ∈ generalizedEigenspace d χ) (z : Z) :
    vermaCharacter hC hY ξ z = χ z := by
  obtain ⟨x, hx⟩ := Function.ne_iff.mp (show (q : V → ℂ) ≠ 0 from fun e => hq.ne (LinearMap.ext (congrFun e)))
  change q x ≠ 0 at hx
  obtain ⟨n, hn⟩ := mem_generalizedEigenspace.mp (hχ x) z
  have hp (k : ℕ) : q (((lift ℂ d (z : U) - χ z • (1 : Module.End ℂ V)) ^ k) x) =
      (vermaCharacter hC hY ξ z - χ z) ^ k * q x := by
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ', Module.End.mul_apply, LinearMap.sub_apply, LinearMap.smul_apply,
        Module.End.one_apply, map_sub, hq.central hC hY, map_smul, smul_eq_mul, ih,
        pow_succ', mul_assoc, sub_mul]
  have h := hp n
  rw [hn, map_zero] at h
  by_contra hne
  exact (mul_ne_zero (pow_ne_zero n (sub_ne_zero.mpr hne)) hx) h.symm

end IsCoinvariantWeight

end Langlands.RealReductive
