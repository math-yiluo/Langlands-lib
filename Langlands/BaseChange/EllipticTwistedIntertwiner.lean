import Langlands.BaseChange.Norm
import Mathlib.LinearAlgebra.Charpoly.ToMatrix
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Invertibility of elliptic twisted intertwiners

For a cyclic algebra `E/F` with generator `σ`, a σ-elliptic `δ ∈ GL_n(E)`, an arbitrary
`η ∈ GL_n(E)` and a nonzero matrix `M` with `δ M^σ = M η`, the matrix `M` is invertible
(`isUnit_of_sigmaElliptic_intertwines`). See the paired Markdown.
-/

namespace Langlands.BaseChange

open Langlands.JacquetLanglands Matrix _root_.Polynomial

universe u v

variable {F : Type u} [Field F] {E : Type v} [Field E] [Algebra F E]
variable {σ : E ≃ₐ[F] E} {l n : ℕ}

private theorem map_one_algEquiv (M : Matrix (Fin n) (Fin n) E) :
    M.map ((1 : E ≃ₐ[F] E) : E →+* E) = M := by
  ext
  rfl

/-- Iterating `δ M^σ = M η` gives `N_k(δ) M^{σ^k} = M N_k(η)` for the partial norms. -/
private theorem cyclicNorm_mul_map (δ η : GeneralLinear n E)
    (M : Matrix (Fin n) (Fin n) E)
    (hM : δ.val * M.map (σ : E →+* E) = M * η.val) (k : ℕ) :
    (cyclicNorm σ k δ).val * M.map ((σ ^ k : E ≃ₐ[F] E) : E →+* E) =
      M * (cyclicNorm σ k η).val := by
  induction k with
  | zero =>
    simp only [cyclicNorm_zero, Units.val_one, one_mul, mul_one, pow_zero]
    exact map_one_algEquiv M
  | succ k ih =>
    have he : (M.map (σ : E →+* E)).map ((σ ^ k : E ≃ₐ[F] E) : E →+* E) =
        M.map ((σ ^ (k + 1) : E ≃ₐ[F] E) : E →+* E) := by
      ext i j
      simp [pow_succ, AlgEquiv.mul_apply]
    have hs := congrArg
      (fun N : Matrix (Fin n) (Fin n) E => N.map ((σ ^ k : E ≃ₐ[F] E) : E →+* E))
      hM
    simp only [Matrix.map_mul, he] at hs
    simp only [cyclicNorm_succ, Units.val_mul]
    rw [mul_assoc, show (entrywiseAut (σ ^ k) n δ).val =
        δ.val.map ((σ ^ k : E ≃ₐ[F] E) : E →+* E) from rfl, hs, ← mul_assoc, ih]
    exact mul_assoc _ _ _

/-- The `σ`-semilinear map `x ↦ δ x^σ` of `E^n`. -/
private def semilinearAction (σ : E ≃ₐ[F] E) (δ : GeneralLinear n E) :
    (Fin n → E) →ₛₗ[(σ : E →+* E)] (Fin n → E) where
  toFun x := δ.val *ᵥ fun i => σ (x i)
  map_add' x y := by
    simp only [Pi.add_apply, map_add]
    exact Matrix.mulVec_add _ _ _
  map_smul' a x := by
    change δ.val *ᵥ (fun i => σ (a * x i)) = σ a • (δ.val *ᵥ (fun i => σ (x i)))
    simp only [map_mul]
    exact Matrix.mulVec_smul δ.val (σ a) (fun i => σ (x i))

private theorem semilinearAction_surjective (δ : GeneralLinear n E) :
    Function.Surjective (semilinearAction σ δ) := by
  intro x
  refine ⟨fun i => σ.symm (((δ⁻¹).val *ᵥ x) i), ?_⟩
  change δ.val *ᵥ (fun i => σ (σ.symm (((δ⁻¹).val *ᵥ x) i))) = x
  simp only [AlgEquiv.apply_symm_apply, Matrix.mulVec_mulVec, Units.mul_inv, Matrix.one_mulVec]

private theorem semilinearAction_mulVec (δ : GeneralLinear n E)
    (M : Matrix (Fin n) (Fin n) E) (x : Fin n → E) :
    semilinearAction σ δ (M *ᵥ x) =
      (δ.val * M.map (σ : E →+* E)) *ᵥ (fun i => σ (x i)) := by
  change δ.val *ᵥ (fun i => σ ((M *ᵥ x) i)) = _
  rw [show (fun i => σ ((M *ᵥ x) i)) =
      M.map (σ : E →+* E) *ᵥ (fun i => σ (x i)) from
    funext (RingHom.map_mulVec (σ : E →+* E) M x)]
  exact Matrix.mulVec_mulVec _ _ _

/-- If a `φ`-semilinear map `S` satisfies `T ∘ S = S ∘ U`, then `p^φ(T) ∘ S = S ∘ p(U)`. -/
private theorem aeval_map_apply_of_intertwines
    {V W : Type*} [AddCommGroup V] [Module E V] [AddCommGroup W] [Module E W]
    {φ : E →+* E} (S : V →ₛₗ[φ] W) (U : Module.End E V) (T : Module.End E W)
    (h : ∀ x, T (S x) = S (U x)) (p : E[X]) (x : V) :
    (aeval T (p.map φ)) (S x) = S ((aeval U p) x) := by
  have hpows (k : ℕ) : (T ^ k) (S x) = S ((U ^ k) x) := by
    induction k with
    | zero => rfl
    | succ k ih =>
      rw [pow_succ', pow_succ', Module.End.mul_apply, Module.End.mul_apply, ih, h]
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [Polynomial.map_add, map_add, LinearMap.add_apply, hp, hq]
  | monomial k a =>
    rw [Polynomial.map_monomial, aeval_monomial, aeval_monomial]
    simp only [Algebra.algebraMap_eq_smul_one, smul_mul_assoc, one_mul, LinearMap.smul_apply,
      LinearMap.map_smulₛₗ, hpows]

set_option maxHeartbeats 800000 in
/-- If `δ` is σ-elliptic and a nonzero matrix `M` satisfies `δ M^σ = M η`, then `M` is
invertible. -/
theorem isUnit_of_sigmaElliptic_intertwines (hσ : IsCyclicAlgebra σ l)
    {δ η : GeneralLinear n E} (hδ : IsSigmaElliptic σ l δ)
    {M : Matrix (Fin n) (Fin n) E} (hM : M ≠ 0)
    (hinter : δ.val * M.map (σ : E →+* E) = M * η.val) : IsUnit M := by
  obtain ⟨γ, ⟨g, hg⟩, hγ⟩ := hδ
  let V := Fin n → E
  let N := (cyclicNorm σ l δ).val
  let A : Module.End E V := N.mulVecLin
  let U := LinearMap.range M.mulVecLin
  have hU : U ≠ ⊥ := by
    intro h
    apply hM
    apply Matrix.toLin'.injective
    change M.mulVecLin = (0 : Matrix (Fin n) (Fin n) E).mulVecLin
    rw [Matrix.mulVecLin_zero]
    exact LinearMap.range_eq_bot.mp h
  have : Nontrivial U := Submodule.nontrivial_iff_ne_bot.mpr hU
  have hN : N * M = M * (cyclicNorm σ l η).val := by
    have h := cyclicNorm_mul_map δ η M hinter l
    rw [hσ.pow_eq_one, map_one_algEquiv] at h
    exact h
  have hA : ∀ x ∈ U, A x ∈ U := by
    rintro _ ⟨x, rfl⟩
    refine ⟨(cyclicNorm σ l η).val *ᵥ x, ?_⟩
    change M *ᵥ ((cyclicNorm σ l η).val *ᵥ x) = N *ᵥ (M *ᵥ x)
    rw [Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, hN]
  let T : Module.End E U := A.restrict hA
  have hSM (x : V) : semilinearAction σ δ (M.mulVecLin x) =
      M.mulVecLin (semilinearAction σ η x) := by
    change semilinearAction σ δ (M *ᵥ x) = M *ᵥ (η.val *ᵥ (fun i => σ (x i)))
    rw [semilinearAction_mulVec, hinter, Matrix.mulVec_mulVec]
  have hS : ∀ x ∈ U, semilinearAction σ δ x ∈ U := by
    rintro _ ⟨x, rfl⟩
    exact ⟨semilinearAction σ η x, (hSM x).symm⟩
  let S := (semilinearAction σ δ).restrict hS
  have hSsurj : Function.Surjective S := by
    rintro ⟨_, ⟨x, rfl⟩⟩
    obtain ⟨y, hy⟩ := semilinearAction_surjective (σ := σ) η x
    refine ⟨⟨M.mulVecLin y, LinearMap.mem_range_self _ _⟩, Subtype.ext ?_⟩
    change semilinearAction σ δ (M.mulVecLin y) = M.mulVecLin x
    rw [hSM, hy]
  have hcomm (x : U) : T (S x) = S (T x) := by
    have he := entrywiseAut_cyclicNorm σ l δ
    rw [hσ.pow_eq_one, entrywiseAut_one_apply] at he
    have hmat : δ.val * N.map (σ : E →+* E) = N * δ.val := by
      have h := congrArg (fun b : GeneralLinear n E => δ * b) he
      change δ * entrywiseAut σ n (cyclicNorm σ l δ) =
        δ * (δ⁻¹ * cyclicNorm σ l δ * δ) at h
      rw [← mul_assoc, ← mul_assoc, mul_inv_cancel, one_mul] at h
      exact congrArg Units.val h
    apply Subtype.ext
    change N *ᵥ (δ.val *ᵥ (fun i => σ (x.val i))) = semilinearAction σ δ (N *ᵥ x.val)
    rw [semilinearAction_mulVec, hmat, Matrix.mulVec_mulVec]
  let p := minpoly E T
  have hpm : p.Monic := minpoly.monic ⟨T.charpoly, T.charpoly_monic, T.aeval_self_charpoly⟩
  have hfix : p.map (σ : E →+* E) = p := by
    have h0 : aeval T (p.map (σ : E →+* E)) = 0 := by
      ext x
      obtain ⟨y, rfl⟩ := hSsurj x
      rw [aeval_map_apply_of_intertwines S T T hcomm, show aeval T p = 0 from minpoly.aeval E T,
        LinearMap.zero_apply, map_zero, LinearMap.zero_apply]
    refine eq_of_monic_of_dvd_of_natDegree_le hpm (hpm.map _) (minpoly.dvd E T h0) ?_
    exact (natDegree_map _).le
  obtain ⟨q, hq⟩ : ∃ q : F[X], q.map (algebraMap F E) = p := by
    apply (Polynomial.mem_map_range (algebraMap F E)).mpr
    intro k
    apply hσ.2.2.2.2
    have h := congrArg (fun r : E[X] => r.coeff k) hfix
    rw [coeff_map] at h
    exact h
  have hpoly : A.charpoly = γ.val.charpoly.map (algebraMap F E) := by
    have h := congrArg (fun b : GeneralLinear n E => b.val.charpoly) hg
    change ((g⁻¹ * cyclicNorm σ l δ * g).val).charpoly =
      (γ.val.map (algebraMap F E)).charpoly at h
    change N.mulVecLin.charpoly = _
    rw [Matrix.charpoly_mulVecLin]
    simpa only [N, Units.val_mul, Matrix.coe_units_inv,
      Matrix.charpoly_units_conj', Matrix.charpoly_map] using h
  have hdiv : p ∣ A.charpoly := by
    apply minpoly.dvd E T
    apply LinearMap.ext
    intro x
    apply Subtype.ext
    have h := aeval_map_apply_of_intertwines (φ := RingHom.id E) U.subtype T A
      (fun _ => rfl) A.charpoly x
    rw [Polynomial.map_id, A.aeval_self_charpoly, LinearMap.zero_apply] at h
    exact h.symm
  obtain ⟨r, hr⟩ := (Polynomial.map_dvd_map' (algebraMap F E)).mp
    (show q.map (algebraMap F E) ∣ γ.val.charpoly.map (algebraMap F E) from hq ▸ hpoly ▸ hdiv)
  have hqnu : ¬ IsUnit q := by
    intro h
    have hmap : IsUnit (q.map (algebraMap F E)) := h.map (Polynomial.mapRingHom _)
    rw [hq] at hmap
    exact minpoly.not_isUnit E T hmap
  have hqne : q ≠ 0 := by
    intro h
    exact hpm.ne_zero (by simpa [h] using hq.symm)
  have hru := (hγ.2.isUnit_or_isUnit hr).resolve_left hqnu
  have hn : n = p.natDegree := by
    have hdegree : γ.val.charpoly.natDegree = n := by simp
    rw [hr, natDegree_mul hqne (IsUnit.ne_zero hru),
      natDegree_eq_zero_of_isUnit hru, add_zero, ← natDegree_map (algebraMap F E), hq] at hdegree
    exact hdegree.symm
  have hle : p.natDegree ≤ Module.finrank E U := by
    simpa only [p, LinearMap.charpoly_natDegree] using _root_.Polynomial.natDegree_le_of_dvd
      (LinearMap.minpoly_dvd_charpoly T) (LinearMap.charpoly_monic T).ne_zero
  have htop : U = ⊤ := Submodule.eq_top_of_finrank_eq
    ((Submodule.finrank_le U).antisymm (by simpa [Module.finrank_fintype_fun_eq_card, hn] using hle))
  exact Matrix.mulVec_surjective_iff_isUnit.mp (LinearMap.range_eq_top.mp htop)

end Langlands.BaseChange
