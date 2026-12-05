import Langlands.Representation.Archimedean.RelativeCohomologyLocalRetraction

/-! # Injectivity on relative cohomology from Casimir-finite retractions

The module proves two conditional criteria; their hypotheses are independent of each other.

* `exists_retraction_of_finite_casimirKernels`: let `ι : A → M` be an injective map of
  `(𝔤, K)`-modules, where the action of `K` on `A` is covariant for `P.ad`, `M` carries a
  definite invariant sesquilinear form and a self-adjoint locally finite operator `H_M`
  restricting to `H_A` on `A`, the restriction `H_A` preserves every Lie-stable subspace of `A`,
  and `A` carries an operator `Ω` commuting with the Lie action whose joint polynomial kernels
  with `H_A` are finite-dimensional. Then for each monic `p` there is an intertwining retraction
  `M → A` on the fixed subspace `translateKernel ρA Ω p = {a | p(Ω)(k a) = 0 for all k}`. The
  theorem's docstring lists the covariance and adjointness hypotheses in full.
* `cohomologyMap_injective_of_finite_retractions`: let the Lie algebra `L` and the coefficient
  modules `W₁`, `W₂` be finite-dimensional. If `ι` factors through an injection `j` whose range
  contains the `K`-finite vectors, every finite-dimensional subspace of `A` has an intertwining
  retraction, and the coefficient map `g : W₁ → W₂` has an intertwining left inverse, then
  `ι ⊗ g` induces an injective map on relative cohomology.

The finite-kernel hypotheses alone do not put the coordinates of a cocycle into a translate
kernel. Applying the first criterion to the second requires, in addition, a monic polynomial in
`Ω` killing the `K`-translates of the coordinates, which holds for instance when the span of the
coordinates is `K`-stable and `Ω` is locally finite on it.
-/

noncomputable section

open scoped TensorProduct IsMulCommutative

set_option autoImplicit false

namespace Langlands.Archimedean.GKModuleOrthogonal

open Langlands.Archimedean.ComplexTemperedComplement Langlands.Archimedean.HarishChandraPair

attribute [local instance 100] LieRing.ofAssociativeRing

section Polynomials

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

theorem commute_aeval_of_commute {S T : Module.End ℂ V} (h : Commute S T) (p : Polynomial ℂ) :
    Commute S (Polynomial.aeval T p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq => simpa only [map_add] using hp.add_right hq
  | monomial n c =>
    rw [Polynomial.aeval_monomial]
    exact (Algebra.commute_algebraMap_right c S).mul_right (h.pow_right n)

/-- A finite-dimensional space of vectors each killed by a monic polynomial in `T` is killed by
a single monic polynomial in `T`: the product of the polynomials of a basis. -/
theorem exists_monic_forall_aeval_eq_zero (T : Module.End ℂ V) (G : Submodule ℂ V)
    [FiniteDimensional ℂ G]
    (h : ∀ v ∈ G, ∃ p : Polynomial ℂ, p.Monic ∧ Polynomial.aeval T p v = 0) :
    ∃ p : Polynomial ℂ, p.Monic ∧ ∀ v ∈ G, Polynomial.aeval T p v = 0 := by
  classical
  let b := Module.finBasis ℂ G
  choose p hp hpv using fun i => h (b i : V) (b i).2
  refine ⟨∏ i, p i, Polynomial.monic_prod_of_monic _ _ fun i _ => hp i, fun v hv => ?_⟩
  have hbasis (i : Fin (Module.finrank ℂ G)) : Polynomial.aeval T (∏ i, p i) (b i : V) = 0 := by
    rw [← Finset.mul_prod_erase Finset.univ p (Finset.mem_univ i), mul_comm, map_mul,
      Module.End.mul_apply, hpv i, map_zero]
  have hv' : (⟨v, hv⟩ : G) = ∑ i, b.repr ⟨v, hv⟩ i • b i := (b.sum_repr _).symm
  have hvV : v = ∑ i, b.repr ⟨v, hv⟩ i • (b i : V) := by
    calc v = ((⟨v, hv⟩ : G) : V) := rfl
      _ = ((∑ i, b.repr ⟨v, hv⟩ i • b i : G) : V) := by rw [← hv']
      _ = ∑ i, b.repr ⟨v, hv⟩ i • (b i : V) := by
        simp only [Submodule.coe_sum, Submodule.coe_smul]
  rw [hvV, map_sum]
  exact Finset.sum_eq_zero fun i _ => by rw [map_smul, hbasis i, smul_zero]

/-- Integrality of a combination of two commuting operators: for fixed `S`, `T`, `c`, `p` and
`q`, one monic polynomial `r` satisfies `r(S + c T) v = 0` for every vector `v` in the joint
kernel of `p(S)` and `q(T)`. -/
theorem exists_monic_aeval_add_smul_eq_zero {S T : Module.End ℂ V} (hST : Commute S T) (c : ℂ)
    {p q : Polynomial ℂ} (hp : p.Monic) (hq : q.Monic) :
    ∃ r : Polynomial ℂ, r.Monic ∧ ∀ v, Polynomial.aeval S p v = 0 →
      Polynomial.aeval T q v = 0 → Polynomial.aeval (S + c • T) r v = 0 := by
  let N : Submodule ℂ V := LinearMap.ker (Polynomial.aeval S p) ⊓ LinearMap.ker (Polynomial.aeval T q)
  have hSN : ∀ v ∈ N, S v ∈ N := by
    intro v hv
    refine ⟨LinearMap.mem_ker.mpr ?_, LinearMap.mem_ker.mpr ?_⟩
    · rw [← Module.End.mul_apply, ((commute_aeval_of_commute (Commute.refl S) p).eq).symm,
        Module.End.mul_apply, LinearMap.mem_ker.mp hv.1, map_zero]
    · rw [← Module.End.mul_apply, ((commute_aeval_of_commute hST q).eq).symm,
        Module.End.mul_apply, LinearMap.mem_ker.mp hv.2, map_zero]
  have hTN : ∀ v ∈ N, T v ∈ N := by
    intro v hv
    refine ⟨LinearMap.mem_ker.mpr ?_, LinearMap.mem_ker.mpr ?_⟩
    · rw [← Module.End.mul_apply, ((commute_aeval_of_commute hST.symm p).eq).symm,
        Module.End.mul_apply, LinearMap.mem_ker.mp hv.1, map_zero]
    · rw [← Module.End.mul_apply, ((commute_aeval_of_commute (Commute.refl T) q).eq).symm,
        Module.End.mul_apply, LinearMap.mem_ker.mp hv.2, map_zero]
  let S' : Module.End ℂ N := S.restrict hSN
  let T' : Module.End ℂ N := T.restrict hTN
  have hrestrict (X : Module.End ℂ V) (hX : ∀ v ∈ N, X v ∈ N) (f : Polynomial ℂ) (v : N) :
      ((Polynomial.aeval (X.restrict hX) f v : N) : V) = Polynomial.aeval X f (v : V) := by
    induction f using Polynomial.induction_on' with
    | add f g hf hg => simp only [map_add, LinearMap.add_apply, Submodule.coe_add, hf, hg]
    | monomial n a =>
      simp only [Polynomial.aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply,
        Submodule.coe_smul]
      congr 1
      induction n generalizing v with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih]
        rfl
  have hS'p : Polynomial.aeval S' p = 0 := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    rw [hrestrict, LinearMap.zero_apply, Submodule.coe_zero]
    exact LinearMap.mem_ker.mp v.2.1
  have hT'q : Polynomial.aeval T' q = 0 := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    rw [hrestrict, LinearMap.zero_apply, Submodule.coe_zero]
    exact LinearMap.mem_ker.mp v.2.2
  have hcomm : Commute S' T' := by
    apply LinearMap.ext
    intro v
    apply Subtype.ext
    change S (T v) = T (S v)
    rw [← Module.End.mul_apply, hST.eq, Module.End.mul_apply]
  let R : Subalgebra ℂ (Module.End ℂ N) := Algebra.adjoin ℂ {S', T'}
  have hpair : ({S', T'} : Set (Module.End ℂ N)).Pairwise Commute := by
    intro x hx y hy _
    simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
    rcases hx with rfl | rfl <;> rcases hy with rfl | rfl
    · exact Commute.refl _
    · exact hcomm
    · exact hcomm.symm
    · exact Commute.refl _
  have hRcomm : IsMulCommutative R := Algebra.isMulCommutative_adjoin ℂ hpair
  let : CommRing R :=
    { (inferInstance : Ring R) with
      mul_comm := fun x y => hRcomm.is_comm.comm x y }
  let s : R := ⟨S', Algebra.subset_adjoin (Set.mem_insert _ _)⟩
  let t : R := ⟨T', Algebra.subset_adjoin (Set.mem_insert_of_mem _ (Set.mem_singleton _))⟩
  have hs : IsIntegral ℂ s := ⟨p, hp, by
    apply Subtype.ext
    rw [← Polynomial.aeval_def, Polynomial.aeval_subalgebra_coe]
    exact hS'p⟩
  have ht : IsIntegral ℂ t := ⟨q, hq, by
    apply Subtype.ext
    rw [← Polynomial.aeval_def, Polynomial.aeval_subalgebra_coe]
    exact hT'q⟩
  obtain ⟨r, hr, hrx⟩ := hs.add (ht.smul c)
  refine ⟨r, hr, fun v hpv hqv => ?_⟩
  have h0 : Polynomial.aeval (s + c • t) r = 0 := by rwa [Polynomial.aeval_def]
  have h1 := congrArg Subtype.val h0
  rw [Polynomial.aeval_subalgebra_coe] at h1
  have hX : ∀ w ∈ N, (S + c • T) w ∈ N := fun w hw => N.add_mem (hSN w hw) (N.smul_mem c (hTN w hw))
  have heq : (S + c • T).restrict hX = (s + c • t : R) := by
    apply LinearMap.ext
    intro w
    rfl
  have h2 := hrestrict (S + c • T) hX r ⟨v, hpv, hqv⟩
  rw [heq, h1] at h2
  exact h2.symm

end Polynomials

section Retraction

variable {K L A M : Type*} [Group K] [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M]
  (P : HarishChandraPair K L)
  {ρA : Representation ℂ K A} {πA : L →ₗ⁅ℂ⁆ Module.End ℂ A}
  {ρM : Representation ℂ K M} {πM : L →ₗ⁅ℂ⁆ Module.End ℂ M}

/-- The vectors `a` such that `p(Ω)` kills every translate `k • a`, `k ∈ K`. -/
def translateKernel (ρ : Representation ℂ K A) (Ω : Module.End ℂ A) (p : Polynomial ℂ) :
    Submodule ℂ A :=
  ⨅ k : K, LinearMap.ker (Polynomial.aeval Ω p ∘ₗ ρ k)

theorem mem_translateKernel {ρ : Representation ℂ K A} {Ω : Module.End ℂ A} {p : Polynomial ℂ}
    {a : A} : a ∈ translateKernel ρ Ω p ↔ ∀ k, Polynomial.aeval Ω p (ρ k a) = 0 := by
  simp only [translateKernel, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply]

/-- **Retractions from finite joint Casimir kernels.** Let `ι : A → M` be an injective map of
`(𝔤, K)`-modules, where the action of `K` on `A` is covariant for `P.ad`:
`k (X a) = (Ad k X)(k a)`. Let `B` be a definite `K`-invariant form on `M` for which every Lie
operator has an adjoint up to a scalar, and let `H_M` be a self-adjoint locally finite operator
on `M` restricting to `H_A` on `A`, where `H_A` preserves every Lie-stable subspace of `A`. Let
`Ω` commute with the Lie action on `A`, and assume the joint kernels of `p(Ω)` and `q(H_A)` are
finite-dimensional. Then for every monic `p` there is an intertwiner `r : M → A` with
`r (ι a) = a` whenever `p(Ω)` kills every `K`-translate of `a`. -/
theorem exists_retraction_of_finite_casimirKernels
    (ι : coefficientIntertwiners ρA πA ρM πM) (hι : Function.Injective ι.1)
    (hAcov : ∀ k X a, ρA k (πA X a) = πA (P.ad k X) (ρA k a))
    (B : M →ₗ[ℂ] M →ₗ⋆[ℂ] ℂ) (hB : ∀ v, B v v = 0 → v = 0)
    (hBK : ∀ k v w, B (ρM k v) (ρM k w) = B v w)
    (hBL : ∀ X : L, ∃ (Y : L) (c : ℂ), ∀ v w, B (πM X v) w = B v (πM Y w) + c * B v w)
    (HM : Module.End ℂ M) (hHM : ∀ x y, B (HM x) y = B x (HM y))
    (hHMfin : ∀ v, ∃ p : Polynomial ℂ, p.Monic ∧ Polynomial.aeval HM p v = 0)
    (HA : Module.End ℂ A) (hιH : ∀ a, ι.1 (HA a) = HM (ι.1 a))
    (hHA : ∀ U : Submodule ℂ A, (∀ X, ∀ a ∈ U, πA X a ∈ U) → ∀ a ∈ U, HA a ∈ U)
    (Ω : Module.End ℂ A) (hΩ : ∀ X a, Ω (πA X a) = πA X (Ω a))
    (hfin : ∀ p q : Polynomial ℂ, p.Monic → q.Monic → FiniteDimensional ℂ
      ↥(LinearMap.ker (Polynomial.aeval Ω p) ⊓ LinearMap.ker (Polynomial.aeval HA q)))
    (p : Polynomial ℂ) (hp : p.Monic) :
    ∃ r : coefficientIntertwiners ρM πM ρA πA,
      ∀ a ∈ translateKernel ρA Ω p, r.1 (ι.1 a) = a := by
  obtain ⟨hιK, hιL⟩ := mem_coefficientIntertwiners.mp ι.2
  have hΩp (X : L) (a : A) : Polynomial.aeval Ω p (πA X a) = πA X (Polynomial.aeval Ω p a) := by
    have hc : Commute (πA X) Ω := LinearMap.ext fun a => (hΩ X a).symm
    rw [← Module.End.mul_apply, ← ((commute_aeval_of_commute hc p).eq), Module.End.mul_apply]
  let U' : Submodule ℂ A := translateKernel ρA Ω p
  have hmemU' {a : A} : a ∈ U' ↔ ∀ k, Polynomial.aeval Ω p (ρA k a) = 0 := mem_translateKernel
  have hU'K : ∀ k, ∀ a ∈ U', ρA k a ∈ U' := by
    intro k a ha
    refine hmemU'.mpr fun k' => ?_
    have := hmemU'.mp ha (k' * k)
    rwa [map_mul, Module.End.mul_apply] at this
  have hU'L : ∀ X, ∀ a ∈ U', πA X a ∈ U' := by
    intro X a ha
    refine hmemU'.mpr fun k => ?_
    rw [hAcov, hΩp, hmemU'.mp ha k, map_zero]
  let U : Submodule ℂ M := U'.map ι.1
  have hUK : ∀ k, ∀ v ∈ U, ρM k v ∈ U := by
    rintro k _ ⟨a, ha, rfl⟩
    exact ⟨ρA k a, hU'K k a ha, hιK k a⟩
  have hUL : ∀ X, ∀ v ∈ U, πM X v ∈ U := by
    rintro X _ ⟨a, ha, rfl⟩
    exact ⟨πA X a, hU'L X a ha, hιL X a⟩
  have hUH : ∀ v ∈ U, HM v ∈ U := by
    rintro _ ⟨a, ha, rfl⟩
    exact ⟨HA a, hHA U' hU'L a ha, hιH a⟩
  have hιHq (q : Polynomial ℂ) (a : A) :
      ι.1 (Polynomial.aeval HA q a) = Polynomial.aeval HM q (ι.1 a) := by
    induction q using Polynomial.induction_on' with
    | add f g hf hg => simp only [map_add, LinearMap.add_apply, hf, hg]
    | monomial n c =>
      simp only [Polynomial.aeval_monomial, Module.End.mul_apply, Module.algebraMap_end_apply,
        map_smul]
      congr 1
      induction n generalizing a with
      | zero => rfl
      | succ n ih =>
        rw [pow_succ, pow_succ, Module.End.mul_apply, Module.End.mul_apply, ih, hιH]
  have hFinite (q : Polynomial ℂ) (hq : q.Monic) :
      FiniteDimensional ℂ ↥(U ⊓ LinearMap.ker (Polynomial.aeval HM q)) := by
    have := hfin p q hp hq
    have hle : U ⊓ LinearMap.ker (Polynomial.aeval HM q) ≤
        (LinearMap.ker (Polynomial.aeval Ω p) ⊓ LinearMap.ker (Polynomial.aeval HA q)).map ι.1 := by
      rintro _ ⟨⟨a, ha, rfl⟩, hq'⟩
      refine ⟨a, ⟨LinearMap.mem_ker.mpr ?_, LinearMap.mem_ker.mpr ?_⟩, rfl⟩
      · have h1 := hmemU'.mp ha 1
        rwa [map_one, Module.End.one_apply] at h1
      · apply hι
        rw [hιHq, map_zero]
        exact LinearMap.mem_ker.mp hq'
    exact Submodule.finiteDimensional_of_le hle
  have hc : IsCompl U (orth B U) :=
    isCompl_orth_of_finite_inf_polynomialKernels B hB HM hHM hHMfin U hUH hFinite
  have horthK : ∀ k, ∀ v ∈ orth B U, ρM k v ∈ orth B U := orth_invariant B hBK U hUK
  have horthL : ∀ X, ∀ v ∈ orth B U, πM X v ∈ orth B U := orth_lie_invariant B hBL U hUL
  let e : U' ≃ₗ[ℂ] U := Submodule.equivMapOfInjective ι.1 hι U'
  let r : M →ₗ[ℂ] A := U'.subtype ∘ₗ e.symm.toLinearMap ∘ₗ U.projectionOnto (orth B U) hc
  have hr (v : M) : ι.1 (r v) = U.projection (orth B U) hc v := by
    change ι.1 ((e.symm (U.projectionOnto (orth B U) hc v) : U') : A) = _
    rw [Submodule.map_equivMapOfInjective_symm_apply]
    rfl
  have hrK : ∀ k v, r (ρM k v) = ρA k (r v) := by
    intro k v
    apply hι
    rw [hr, hιK, hr]
    exact projection_comm hc (ρM k) (hUK k) (horthK k) v
  have hrL : ∀ X v, r (πM X v) = πA X (r v) := by
    intro X v
    apply hι
    rw [hr, hιL, hr]
    exact projection_comm hc (πM X) (hUL X) (horthL X) v
  refine ⟨⟨r, mem_coefficientIntertwiners.mpr ⟨hrK, hrL⟩⟩, fun a ha => ?_⟩
  apply hι
  change ι.1 (r (ι.1 a)) = ι.1 a
  rw [hr]
  exact Submodule.projection_apply_of_mem_left hc ⟨a, ha, rfl⟩

end Retraction

end Langlands.Archimedean.GKModuleOrthogonal

namespace Langlands.Archimedean.HarishChandraPair

open Langlands.Archimedean.GKModuleOrthogonal

attribute [local instance 100] LieRing.ofAssociativeRing

variable {K L A M M' W₁ W₂ : Type*} [Group K] [LieRing L] [LieAlgebra ℂ L]
  [AddCommGroup A] [Module ℂ A] [AddCommGroup M] [Module ℂ M] [AddCommGroup M'] [Module ℂ M']
  [AddCommGroup W₁] [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂]
  (P : HarishChandraPair K L)
  {ρA : Representation ℂ K A} {πA : L →ₗ⁅ℂ⁆ Module.End ℂ A}
  {ρM : Representation ℂ K M} {πM : L →ₗ⁅ℂ⁆ Module.End ℂ M}
  {ρM' : Representation ℂ K M'} {πM' : L →ₗ⁅ℂ⁆ Module.End ℂ M'}
  {σ₁ : Representation ℂ K W₁} {τ₁ : L →ₗ⁅ℂ⁆ Module.End ℂ W₁}
  {σ₂ : Representation ℂ K W₂} {τ₂ : L →ₗ⁅ℂ⁆ Module.End ℂ W₂}

/-- Expansion of a tensor in a basis of its right factor. -/
theorem tensor_eq_sum_basis_right {ι : Type*} [Fintype ι] (b : Module.Basis ι ℂ W₁)
    (y : A ⊗[ℂ] W₁) :
    y = ∑ j, ((TensorProduct.rid ℂ A).toLinearMap ∘ₗ (b.coord j).lTensor A) y ⊗ₜ b j := by
  induction y using TensorProduct.inductionOn with
  | tmul v w =>
    simp only [LinearMap.comp_apply, LinearMap.lTensor_tmul, LinearEquiv.coe_coe,
      TensorProduct.rid_tmul, TensorProduct.smul_tmul, ← TensorProduct.tmul_sum,
      Module.Basis.coord_apply]
    rw [b.sum_repr]
  | add x y hx hy =>
    simp only [map_add, TensorProduct.add_tmul, Finset.sum_add_distrib]
    rw [← hx, ← hy]

/-- **Injectivity from retractions on finite subspaces.** Let the Lie algebra `L` be
finite-dimensional, and let `ι : A → M` be a map of
`(𝔤, K)`-modules factoring as `j ∘ ι'` through an injective `j : M' → M` whose image contains
every `K`-finite vector, and let `g : W₁ → W₂` be a map of finite-dimensional coefficient
modules with an intertwining left inverse. If for every finite-dimensional subspace `G ⊆ A`
there is an intertwiner `r : M' → A` with `r (ι' a) = a` on `G`, then `ι ⊗ g` induces an
injective map on relative cohomology. -/
theorem cohomologyMap_injective_of_finite_retractions [Module.Finite ℂ L]
    [Module.Finite ℂ W₁] [Module.Finite ℂ W₂]
    (ι : coefficientIntertwiners ρA πA ρM πM) (ι' : coefficientIntertwiners ρA πA ρM' πM')
    (j : coefficientIntertwiners ρM' πM' ρM πM) (hj : Function.Injective j.1)
    (hrange : ∀ v, FiniteVectors.IsFiniteVector ρM v → v ∈ LinearMap.range j.1)
    (hι : ∀ a, j.1 (ι'.1 a) = ι.1 a)
    (g : coefficientIntertwiners σ₁ τ₁ σ₂ τ₂) (s : coefficientIntertwiners σ₂ τ₂ σ₁ τ₁)
    (hs : ∀ w, s.1 (g.1 w) = w)
    (hret : ∀ G : Submodule ℂ A, FiniteDimensional ℂ G →
      ∃ r : coefficientIntertwiners ρM' πM' ρA πA, ∀ a ∈ G, r.1 (ι'.1 a) = a) (q : ℕ) :
    Function.Injective (P.cohomologyMap (tensorMapCoefficientIntertwiners ι g) q) := by
  have hcomp : tensorMapCoefficientIntertwiners ι g =
      coefficientIntertwinersComp (tensorMapCoefficientIntertwiners ι' g)
        (tensorCoefficientIntertwiners σ₂ τ₂ j) := by
    apply Subtype.ext
    apply TensorProduct.ext'
    intro a w
    change TensorProduct.map ι.1 g.1 (a ⊗ₜ w) =
      (j.1.rTensor W₂) (TensorProduct.map ι'.1 g.1 (a ⊗ₜ w))
    rw [TensorProduct.map_tmul, TensorProduct.map_tmul, LinearMap.rTensor_tmul, hι]
  rw [hcomp, cohomologyMap_comp]
  refine (P.cohomologyMap_tensor_bijective σ₂ τ₂ j hj hrange q).1.comp ?_
  refine P.cohomologyMap_injective_of_cocycle_retractions _ q fun c _ => ?_
  classical
  let b := Module.finBasis ℂ W₁
  let coord : Fin (Module.finrank ℂ W₁) → (A ⊗[ℂ] W₁ →ₗ[ℂ] A) := fun l =>
    (TensorProduct.rid ℂ A).toLinearMap ∘ₗ (b.coord l).lTensor A
  let G : Submodule ℂ A :=
    ⨆ l, Submodule.span ℂ (Set.range ((coord l).compAlternatingMap c))
  have (l : Fin (Module.finrank ℂ W₁)) :
      FiniteDimensional ℂ (Submodule.span ℂ (Set.range ((coord l).compAlternatingMap c))) :=
    finite_span_range_alternatingMap _
  obtain ⟨r, hr⟩ := hret G inferInstance
  refine ⟨tensorMapCoefficientIntertwiners r s, fun x => ?_⟩
  have hmem (l : Fin (Module.finrank ℂ W₁)) : coord l (c x) ∈ G :=
    Submodule.mem_iSup_of_mem l (Submodule.subset_span ⟨x, rfl⟩)
  rw [tensorMapCoefficientIntertwiners_coe, tensorMapCoefficientIntertwiners_coe]
  conv_lhs => rw [tensor_eq_sum_basis_right b (c x)]
  conv_rhs => rw [tensor_eq_sum_basis_right b (c x)]
  simp only [map_sum, TensorProduct.map_tmul, hs]
  exact Finset.sum_congr rfl fun l _ => by rw [hr _ (hmem l)]

end Langlands.Archimedean.HarishChandraPair
