import Langlands.RingTheory.Smooth.HypersurfaceJacobianSmoothStatement
import Mathlib.RingTheory.Smooth.StandardSmoothOfFree
import Mathlib.RingTheory.Etale.Kaehler
import Mathlib.RingTheory.TensorProduct.Free
import Mathlib.RingTheory.Localization.Module
import Mathlib.RingTheory.Localization.Away.AdjoinRoot

/-! # The Jacobian criterion for a hypersurface in a standard smooth algebra: proof

This module proves `Langlands.RingTheory.HypersurfaceJacobianSmoothStatement`. Let `A` be a
standard smooth `R`-algebra of relative dimension `n + 1`, `h ∈ A` and `q` a prime of `A`
containing `h` at which `dh` does not vanish in `κ(q) ⊗_A Ω[A⁄R]`. Then `A_g ⧸ (h)` is standard
smooth of relative dimension `n` over `R` for some `g ∉ q` (Stacks Project, tags 00T6 and 00TE).

The proof is presentation-free. `Ω[A⁄R]` has a basis `b` of `n + 1` differentials, and `g` is a
coordinate of `dh` in this basis that lies outside `q`. Over `P = A_g` that coordinate is a
unit. For such a `P` and `f ∈ P` the section `Quotient` shows that the conormal map
`(f)/(f²) → P/(f) ⊗_P Ω[P⁄R]` is injective, so `H¹(P/(f) / R) = 0`, and that `Ω[P/(f) ⁄ R]` is
free on the images of the remaining `n` basis vectors. Mathlib's characterization
`Algebra.IsStandardSmooth.of_basis_kaehlerDifferential` then gives standard smoothness, and the
rank of `Ω` gives the relative dimension.

## Main results

- `isStandardSmoothOfRelativeDimension_quotient`: the quotient of a formally smooth, finitely
  presented algebra by an element one of whose differential coordinates is a unit.
- `hypersurfaceJacobianSmooth`: the statement `HypersurfaceJacobianSmoothStatement`.
-/

universe u v

open scoped TensorProduct
open KaehlerDifferential

namespace Langlands.RingTheory.HypersurfaceJacobianSmooth

section Quotient

variable {R : Type*} {P : Type*} [CommRing R] [CommRing P] [Algebra R P]
variable {K : Type*} (b : Module.Basis K P Ω[P⁄R]) (f : P)

/-- In `S ⊗_P Ω[P⁄R]` with `S = P/(f)`, one has `1 ⊗ d(t f) = t · (1 ⊗ df)` for `t ∈ P`,
because `f` vanishes in `S`. -/
theorem tmul_D_mul (t : P) :
    (1 : P ⧸ Ideal.span {f}) ⊗ₜ[P] D R P (t * f) =
      (Ideal.Quotient.mk (Ideal.span {f}) t) • ((1 : P ⧸ Ideal.span {f}) ⊗ₜ[P] D R P f) := by
  have hf : Ideal.Quotient.mk (Ideal.span {f}) f = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self f)
  rw [Derivation.leibniz, TensorProduct.tmul_add, ← TensorProduct.smul_tmul,
    ← TensorProduct.smul_tmul, TensorProduct.smul_tmul']
  simp only [Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq, hf,
    TensorProduct.zero_tmul, add_zero, Algebra.algebraMap_self, RingHom.id_apply]

/-- The kernel of `P → P/(f)` is `(f)`. -/
theorem ker_algebraMap_quotient :
    RingHom.ker (algebraMap P (P ⧸ Ideal.span {f})) = Ideal.span {f} := by
  rw [Ideal.Quotient.algebraMap_eq, Ideal.mk_ker]

/-- The coordinate at `k` of `1 ⊗ x` in the basis of `P/(f) ⊗_P Ω[P⁄R]` obtained from `b` by
base change is the image of the coordinate of `x` in `P/(f)`. -/
theorem basis_repr_one_tmul (x : Ω[P⁄R]) (k : K) :
    (Algebra.TensorProduct.basis (P ⧸ Ideal.span {f}) b).repr
        ((1 : P ⧸ Ideal.span {f}) ⊗ₜ[P] x) k =
      Ideal.Quotient.mk (Ideal.span {f}) (b.repr x k) := by
  simp [Algebra.TensorProduct.basis_repr_tmul]

/-- Every element of the kernel of `S ⊗_P Ω[P⁄R] → Ω[S⁄R]`, for `S = P/(f)`, is a multiple of
`1 ⊗ df`: by exactness of the conormal sequence it comes from `(f)/(f²)`, which is generated
by the class of `f`. -/
theorem exists_eq_smul_of_mapBaseChange_eq_zero (x : (P ⧸ Ideal.span {f}) ⊗[P] Ω[P⁄R])
    (hx : mapBaseChange R P (P ⧸ Ideal.span {f}) x = 0) :
    ∃ t : P, x = (Ideal.Quotient.mk (Ideal.span {f}) t) •
      ((1 : P ⧸ Ideal.span {f}) ⊗ₜ[P] D R P f) := by
  obtain ⟨y, rfl⟩ := (exact_kerCotangentToTensor_mapBaseChange R P (P ⧸ Ideal.span {f})
    Ideal.Quotient.mk_surjective x).mp hx
  obtain ⟨⟨z, hz⟩, rfl⟩ := Ideal.toCotangent_surjective _ y
  rw [ker_algebraMap_quotient, Ideal.mem_span_singleton'] at hz
  obtain ⟨t, rfl⟩ := hz
  exact ⟨t, by rw [kerCotangentToTensor_toCotangent, tmul_D_mul]⟩

variable {f}

/-- If the coordinate of `df` at some `k₀` in the basis `b` is a unit, the conormal map
`(f)/(f²) → S ⊗_P Ω[P⁄R]` of `S = P/(f)` is injective: if `1 ⊗ d(t f) = t · (1 ⊗ df)` vanishes,
its `k₀`-coordinate shows that `t ∈ (f)`, hence `t f ∈ (f)²`. -/
theorem kerCotangentToTensor_injective (k₀ : K) (hf : IsUnit (b.repr (D R P f) k₀)) :
    Function.Injective (kerCotangentToTensor R P (P ⧸ Ideal.span {f})) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨⟨y, hy⟩, rfl⟩ := Ideal.toCotangent_surjective _ x
  have hy' : y ∈ Ideal.span {f} := by rwa [ker_algebraMap_quotient] at hy
  obtain ⟨t, rfl⟩ := Ideal.mem_span_singleton'.mp hy'
  rw [kerCotangentToTensor_toCotangent, tmul_D_mul] at hx
  have h0 := congrArg
    (fun z => (Algebra.TensorProduct.basis (P ⧸ Ideal.span {f}) b).repr z k₀) hx
  simp only [map_smul, Finsupp.smul_apply, basis_repr_one_tmul, smul_eq_mul, map_zero,
    Finsupp.coe_zero, Pi.zero_apply] at h0
  have ht : Ideal.Quotient.mk (Ideal.span {f}) t = 0 :=
    (IsUnit.mul_left_eq_zero (hf.map (Ideal.Quotient.mk (Ideal.span {f})))).mp h0
  rw [Ideal.Quotient.eq_zero_iff_mem, Ideal.mem_span_singleton'] at ht
  obtain ⟨s, rfl⟩ := ht
  rw [Ideal.toCotangent_eq_zero]
  show s * f * f ∈ _
  rw [ker_algebraMap_quotient, pow_two]
  exact Ideal.mul_mem_mul (Ideal.mul_mem_left _ s (Ideal.mem_span_singleton_self f))
    (Ideal.mem_span_singleton_self f)

variable [Fintype K]

/-- If the coordinate of `df` at `k₀` in the basis `b` is a unit, then `Ω[S⁄R]` for
`S = P/(f)` is free on the images of the basis vectors `b k` with `k ≠ k₀`.

`Ω[S⁄R]` is the quotient of the free module `S ⊗_P Ω[P⁄R]` by the multiples of `1 ⊗ df`. These
images are linearly independent because a multiple of `1 ⊗ df` with zero `k₀`-coordinate is
zero, and they span because `df = 0` in `Ω[S⁄R]` expresses the image of `b k₀` through the
others. -/
theorem exists_basis_quotient (k₀ : K) (hf : IsUnit (b.repr (D R P f) k₀)) :
    ∃ b' : Module.Basis {k // k ≠ k₀} (P ⧸ Ideal.span {f}) Ω[(P ⧸ Ideal.span {f})⁄R],
      ∀ k, b' k = map R R P (P ⧸ Ideal.span {f}) (b k) := by
  classical
  set S := P ⧸ Ideal.span {f}
  set c := Algebra.TensorProduct.basis S b
  set φ := mapBaseChange R P S
  set w : S ⊗[P] Ω[P⁄R] := (1 : S) ⊗ₜ[P] D R P f
  have hφc : ∀ k, φ (c k) = map R R P S (b k) := by
    intro k
    simp [φ, c, Algebra.TensorProduct.basis_apply]
  have hu : IsUnit (c.repr w k₀) := by
    rw [basis_repr_one_tmul]
    exact hf.map _
  have hli : LinearIndependent S (φ ∘ (c ∘ Subtype.val : {k // k ≠ k₀} → _)) := by
    refine (c.linearIndependent.comp _ Subtype.val_injective).map ?_
    rw [Submodule.disjoint_def]
    intro x hxspan hxker
    obtain ⟨t, rfl⟩ := exists_eq_smul_of_mapBaseChange_eq_zero f x hxker
    have hle : Submodule.span S (Set.range (c ∘ Subtype.val : {k // k ≠ k₀} → _)) ≤
        LinearMap.ker ((Finsupp.lapply k₀) ∘ₗ c.repr.toLinearMap) := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      simp [k.2]
    have h0 := hle hxspan
    simp only [LinearMap.mem_ker, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply,
      Finsupp.lapply_apply, map_smul, smul_eq_mul] at h0
    have ht : Ideal.Quotient.mk (Ideal.span {f}) t = 0 :=
      (IsUnit.mul_left_eq_zero hu).mp h0
    rw [ht, zero_smul]
  have hsp : ⊤ ≤ Submodule.span S (Set.range (φ ∘ (c ∘ Subtype.val : {k // k ≠ k₀} → _))) := by
    set N := Submodule.span S (Set.range (φ ∘ (c ∘ Subtype.val : {k // k ≠ k₀} → _)))
    have hmem : ∀ k, k ≠ k₀ → φ (c k) ∈ N := fun k hk => Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩
    have hk₀ : φ (c k₀) ∈ N := by
      have hf0 : algebraMap P S f = 0 := by
        rw [Ideal.Quotient.algebraMap_eq]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.mem_span_singleton_self f)
      have hw : φ w = 0 := by
        simp [φ, w, hf0]
      rw [← c.sum_repr w, map_sum, Fintype.sum_eq_add_sum_compl k₀] at hw
      have hrest : ∑ k ∈ {k₀}ᶜ, φ (c.repr w k • c k) ∈ N := by
        refine Submodule.sum_mem _ fun k hk => ?_
        rw [map_smul]
        exact N.smul_mem _ (hmem k (by simpa using hk))
      have hsmul : c.repr w k₀ • φ (c k₀) ∈ N := by
        rw [← map_smul, eq_neg_of_add_eq_zero_left hw]
        exact N.neg_mem hrest
      obtain ⟨u, hu'⟩ := hu
      have := N.smul_mem (↑u⁻¹ : S) hsmul
      rwa [← hu', smul_smul, Units.inv_mul, one_smul] at this
    rintro x -
    obtain ⟨y, rfl⟩ := mapBaseChange_surjective R P S Ideal.Quotient.mk_surjective x
    have hle : Submodule.span S (Set.range c) ≤ N.comap φ := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      by_cases hk : k = k₀
      · subst hk; exact hk₀
      · exact hmem k hk
    exact hle (c.mem_span y)
  refine ⟨Module.Basis.mk hli hsp, fun k => ?_⟩
  rw [Module.Basis.mk_apply]
  exact hφc k

/-- Let `P` be a formally smooth, finitely presented `R`-algebra and `b` a basis of `Ω[P⁄R]`
consisting of `n + 1` differentials. Let `f ∈ P` with `(f) ≠ P` such that the coordinate of `df`
at some `k₀` is a unit. Then `P/(f)` is standard smooth of relative dimension `n` over `R`. -/
theorem isStandardSmoothOfRelativeDimension_quotient [Algebra.FormallySmooth R P]
    [Algebra.FinitePresentation R P] (hb : Set.range b ⊆ Set.range (D R P)) (k₀ : K)
    (hf : IsUnit (b.repr (D R P f) k₀)) (hne : Ideal.span {f} ≠ ⊤) (n : ℕ)
    (hn : Fintype.card K = n + 1) :
    Algebra.IsStandardSmoothOfRelativeDimension n R (P ⧸ Ideal.span {f}) := by
  classical
  have : Algebra.FinitePresentation R (P ⧸ Ideal.span {f}) :=
    Algebra.FinitePresentation.quotient ⟨{f}, by simp⟩
  have : Subsingleton (Algebra.H1Cotangent R (P ⧸ Ideal.span {f})) :=
    (Algebra.FormallySmooth.kerCotangentToTensor_injective_iff (P := P)
      Ideal.Quotient.mk_surjective).mp (kerCotangentToTensor_injective b k₀ hf)
  have : Nontrivial (P ⧸ Ideal.span {f}) := Ideal.Quotient.nontrivial_iff.mpr hne
  obtain ⟨b', hb'⟩ := exists_basis_quotient b k₀ hf
  have hrange : Set.range b' ⊆ Set.range (D R (P ⧸ Ideal.span {f})) := by
    rintro _ ⟨k, rfl⟩
    obtain ⟨x, hx⟩ := hb ⟨k, rfl⟩
    exact ⟨algebraMap P _ x, by rw [hb', ← hx, map_D]⟩
  have : Algebra.IsStandardSmooth R (P ⧸ Ideal.span {f}) :=
    Algebra.IsStandardSmooth.of_basis_kaehlerDifferential b' hrange
  rw [Algebra.IsStandardSmoothOfRelativeDimension.iff_of_isStandardSmooth, rank_eq_card_basis b']
  simp [Fintype.card_subtype_compl, hn]

end Quotient

/-- **The Jacobian criterion for a hypersurface** (Stacks Project, tags 00T6 and 00TE): the
hypersurface `h = 0` in a standard smooth `R`-algebra of relative dimension `n + 1` is standard
smooth of relative dimension `n` on a principal open around each of its points at which `dh`
does not vanish in the cotangent fibre. -/
theorem hypersurfaceJacobianSmooth : HypersurfaceJacobianSmoothStatement.{u, v} := by
  intro R A _ _ _ n hA h q _ hq hdh
  classical
  have : Nontrivial A := ⟨⟨0, 1, fun h01 => Ideal.IsPrime.ne_top ‹q.IsPrime›
    ((Ideal.eq_top_iff_one q).mpr (h01 ▸ q.zero_mem))⟩⟩
  have : Algebra.IsStandardSmooth R A := hA.isStandardSmooth
  obtain ⟨-, I, b, hb⟩ :=
    (Algebra.IsStandardSmooth.iff_exists_basis_kaehlerDifferential (R := R) (S := A)).mp this
  have : Finite I := Module.Finite.finite_basis b
  let : Fintype I := Fintype.ofFinite I
  have hcard : Fintype.card I = n + 1 := by
    have h1 := rank_eq_card_basis b
    rw [Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential (R := R) (n + 1)] at h1
    exact_mod_cast h1.symm
  obtain ⟨k₀, hk₀⟩ : ∃ k, b.repr (D R A h) k ∉ q := by
    by_contra! H
    apply hdh
    apply (Algebra.TensorProduct.basis q.ResidueField b).repr.injective
    ext k
    simp [Algebra.TensorProduct.basis_repr_tmul, Ideal.algebraMap_residueField_eq_zero.mpr (H k)]
  refine ⟨b.repr (D R A h) k₀, hk₀, ?_⟩
  set g := b.repr (D R A h) k₀
  let b' := b.ofIsLocalizedModule (Localization.Away g) (Submonoid.powers g)
    (map R R A (Localization.Away g))
  have hb' : Set.range b' ⊆ Set.range (D R (Localization.Away g)) := by
    rintro _ ⟨k, rfl⟩
    obtain ⟨x, hx⟩ := hb ⟨k, rfl⟩
    refine ⟨algebraMap A _ x, ?_⟩
    rw [Module.Basis.ofIsLocalizedModule_apply, ← hx, map_D R R A (Localization.Away g)]
  have hunit : IsUnit (b'.repr (D R (Localization.Away g) (algebraMap A _ h)) k₀) := by
    rw [← map_D R R A (Localization.Away g), Module.Basis.ofIsLocalizedModule_repr_apply]
    exact IsLocalization.Away.algebraMap_isUnit g
  have hprime : (q.map (algebraMap A (Localization.Away g))).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers g) _ q ‹_›
      ((Ideal.disjoint_powers_iff_notMem_of_isPrime g).mpr hk₀)
  have hne : Ideal.span {algebraMap A (Localization.Away g) h} ≠ ⊤ := by
    intro htop
    apply hprime.ne_top
    rw [eq_top_iff, ← htop, Ideal.span_singleton_le_iff_mem]
    exact Ideal.mem_map_of_mem _ hq
  exact isStandardSmoothOfRelativeDimension_quotient b' hb' k₀ hunit hne n hcard

end Langlands.RingTheory.HypersurfaceJacobianSmooth
