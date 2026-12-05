import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.RingTheory.Ideal.Operations
import Mathlib.Algebra.Algebra.Hom

/-! # Point derivations and generators of a maximal ideal modulo its square

Let `χ : R → k` be a `k`-point of a `k`-algebra `R`, with kernel `m`. A *point derivation* at `χ`
is a `k`-linear map `δ : R → k` with `δ (a * b) = χ a * δ b + χ b * δ a`. Elements `p_i ∈ m`
generate `m` modulo `m²` as soon as every point derivation vanishing on the `p_i` is zero:
otherwise a linear functional on `R` vanishing on `span p + m²` and nonzero at some element of
`m` gives a point derivation `a ↦ φ (a - χ a)` vanishing on the `p_i`. No finiteness is
needed. -/

noncomputable section

namespace Langlands.CommutativeAlgebra

variable {k R : Type*} [Field k] [CommRing R] [Algebra k R]

/-- **Point derivations detect generators of the cotangent space.** If every point derivation
at `χ` that vanishes on the elements `p_i` of the kernel of `χ` is zero, then the `p_i` generate
the kernel of `χ` modulo its square. -/
theorem ker_le_span_sup_sq_of_derivation (χ : R →ₐ[k] k) {ι : Type*} (p : ι → R)
    (hp0 : ∀ i, χ (p i) = 0)
    (hδ : ∀ δ : R →ₗ[k] k, (∀ a b, δ (a * b) = χ a * δ b + χ b * δ a) →
      (∀ i, δ (p i) = 0) → δ = 0) :
    RingHom.ker χ ≤ Ideal.span (Set.range p) ⊔ RingHom.ker χ ^ 2 := by
  intro q hq
  by_contra hqJ
  set J : Ideal R := Ideal.span (Set.range p) ⊔ RingHom.ker χ ^ 2
  obtain ⟨φ, hφq, hφJ⟩ := Submodule.exists_dual_map_eq_bot_of_notMem
    (p := J.restrictScalars k) (x := q) hqJ inferInstance
  have hφ0 : ∀ x ∈ J, φ x = 0 := fun x hx => by
    have hmem : φ x ∈ (J.restrictScalars k).map φ := Submodule.mem_map_of_mem hx
    rw [hφJ] at hmem
    exact (Submodule.mem_bot k).mp hmem
  let δ : R →ₗ[k] k := φ.comp (LinearMap.id - (Algebra.linearMap k R).comp χ.toLinearMap)
  have hδapp : ∀ a, δ a = φ (a - algebraMap k R (χ a)) := fun a => rfl
  have hsub : ∀ a, a - algebraMap k R (χ a) ∈ RingHom.ker χ := fun a => by
    rw [RingHom.mem_ker, map_sub, AlgHom.commutes, Algebra.algebraMap_self, RingHom.id_apply,
      sub_self]
  have hleib : ∀ a b, δ (a * b) = χ a * δ b + χ b * δ a := by
    intro a b
    have hsq : (a - algebraMap k R (χ a)) * (b - algebraMap k R (χ b)) ∈ J :=
      Ideal.mem_sup_right (by rw [sq]; exact Ideal.mul_mem_mul (hsub a) (hsub b))
    have hexp : a * b - algebraMap k R (χ (a * b)) =
        (a - algebraMap k R (χ a)) * (b - algebraMap k R (χ b)) +
          χ a • (b - algebraMap k R (χ b)) + χ b • (a - algebraMap k R (χ a)) := by
      rw [map_mul, map_mul, Algebra.smul_def, Algebra.smul_def]
      ring
    rw [hδapp, hexp, map_add, map_add, hφ0 _ hsq, map_smul, map_smul, hδapp, hδapp,
      smul_eq_mul, smul_eq_mul, zero_add]
  have hδp : ∀ i, δ (p i) = 0 := by
    intro i
    rw [hδapp, hp0, map_zero, sub_zero]
    exact hφ0 _ (Ideal.mem_sup_left (Ideal.subset_span ⟨i, rfl⟩))
  have hδq : δ q ≠ 0 := by
    rw [hδapp, RingHom.mem_ker.mp hq, map_zero, sub_zero]
    exact hφq
  exact hδq (by rw [hδ δ hleib hδp]; rfl)

/-- A point derivation of `S` at `χ` that vanishes on the image of an algebra map `f : A → S` is
zero, provided every element of `S` becomes an image of `f` after multiplication by an image of
`f` not killed by `χ` (as for a quotient of a localization of `A`). -/
theorem eq_zero_of_comp_eq_zero {A S : Type*} [CommRing A] [Algebra k A] [CommRing S]
    [Algebra k S] (χ : S →ₐ[k] k) (f : A →ₐ[k] S)
    (hf : ∀ x : S, ∃ a b : A, f b * x = f a ∧ χ (f b) ≠ 0)
    (δ : S →ₗ[k] k) (hleib : ∀ a b, δ (a * b) = χ a * δ b + χ b * δ a)
    (hδf : ∀ a, δ (f a) = 0) : δ = 0 := by
  ext x
  obtain ⟨a, b, hab, hb⟩ := hf x
  have h := hleib (f b) x
  rw [hab, hδf, hδf, mul_zero, add_zero] at h
  exact (mul_eq_zero.mp h.symm).resolve_left hb

/-- **Dual pairs cutting out a subspace.** Let `f_i` be linear functionals on a
finite-dimensional vector space `V`, all vanishing on a subspace `K`, whose common kernel is
contained in `K`. Then some `r = dim V - dim K` of them, `f_{j_1}, …, f_{j_r}`, together with
vectors `D_1, …, D_r` satisfy `f_{j_b} (D_a) = δ_{ab}`, and these `r` functionals still cut out
`K`. -/
theorem exists_dual_pair_of_ker {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    {ι : Type*} (f : ι → Module.Dual k V) (K : Submodule k V)
    (hK : ∀ i, ∀ v ∈ K, f i v = 0) (hker : ∀ v, (∀ i, f i v = 0) → v ∈ K) :
    ∃ (r : ℕ) (j : Fin r → ι) (D : Fin r → V), Module.finrank k K + r = Module.finrank k V ∧
      (∀ a b, f (j b) (D a) = if a = b then 1 else 0) ∧
      ∀ v, (∀ b, f (j b) v = 0) → v ∈ K := by
  classical
  obtain ⟨t, hts, hspan, hli⟩ := exists_linearIndependent k (Set.range f)
  have : Finite t := hli.finite
  let e : Fin (Nat.card t) ≃ t := (Finite.equivFin t).symm
  have hj : ∀ b, ∃ i, f i = (e b : Module.Dual k V) := fun b => hts (e b).2
  choose j hjf using hj
  let g : Fin (Nat.card t) → Module.Dual k V := fun b => f (j b)
  have hg : g = fun b => (e b : Module.Dual k V) := funext hjf
  have hgli : LinearIndependent k g := by
    rw [hg]
    exact hli.comp e e.injective
  -- the chosen functionals cut out `K`
  have hcut : ∀ v, (∀ b, g b v = 0) → v ∈ K := by
    intro v hv
    apply hker
    have hle : Submodule.span k t ≤ LinearMap.ker (Module.Dual.eval k V v) := by
      rw [Submodule.span_le]
      intro φ hφ
      obtain ⟨b, hb⟩ := e.surjective ⟨φ, hφ⟩
      have h := hv b
      rw [hg] at h
      simp only at h
      rw [hb] at h
      exact h
    intro i
    have hi : f i ∈ Submodule.span k t := hspan ▸ Submodule.subset_span ⟨i, rfl⟩
    exact hle hi
  -- the joint evaluation is surjective
  let Φ : V →ₗ[k] (Fin (Nat.card t) → k) := LinearMap.pi g
  have hΦ : ∀ v b, Φ v b = g b v := fun _ _ => rfl
  have hsurj : Function.Surjective Φ := by
    rw [← LinearMap.dualMap_injective_iff]
    refine (injective_iff_map_eq_zero _).2 fun c hc => ?_
    have hsum : ∑ b, c (Pi.single b 1) • g b = 0 := by
      ext v
      have h1 := congrArg (fun φ : Module.Dual k V => φ v) hc
      simp only [LinearMap.dualMap_apply, LinearMap.zero_apply] at h1
      rw [LinearMap.zero_apply, ← h1, pi_eq_sum_univ (Φ v)]
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, smul_eq_mul, hΦ]
      refine Finset.sum_congr rfl fun b _ => ?_
      rw [mul_comm]
      congr 2
      ext b'
      simp only [Pi.single_apply, @eq_comm _ b' b]
    have hc0 := Fintype.linearIndependent_iff.mp hgli _ hsum
    exact (Pi.basisFun k (Fin (Nat.card t))).ext fun b => by
      rw [Pi.basisFun_apply, LinearMap.zero_apply]
      exact hc0 b
  choose D hD using fun a => hsurj (Pi.single a 1)
  have hkerΦ : LinearMap.ker Φ = K := by
    ext v
    refine ⟨fun hv => hcut v fun b => ?_, fun hv => ?_⟩
    · rw [← hΦ, LinearMap.mem_ker.mp hv]
      rfl
    · rw [LinearMap.mem_ker]
      funext b
      exact hK (j b) v hv
  refine ⟨Nat.card t, j, D, ?_, fun a b => ?_, hcut⟩
  · have h := LinearMap.finrank_range_add_finrank_ker Φ
    rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_fin_fun, hkerΦ] at h
    omega
  · change Φ (D a) b = _
    rw [hD a, Pi.single_apply]
    simp only [@eq_comm _ b a]

end Langlands.CommutativeAlgebra
