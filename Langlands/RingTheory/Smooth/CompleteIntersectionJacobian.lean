import Langlands.RingTheory.Smooth.HypersurfaceJacobianSmoothProof
import Mathlib.LinearAlgebra.Matrix.Rank

/-! # The Jacobian criterion for complete intersections in a standard smooth algebra

Let `A` be a standard smooth `R`-algebra of relative dimension `n + r` and `h₁, …, h_r ∈ A`.
If the differentials `dh_j` have a nonsingular `r × r` minor at a prime `q` containing the `h_j`,
then `A_g ⧸ (h₁, …, h_r)` is standard smooth of relative dimension `n` over `R` for some
`g ∉ q`. This is a sufficient criterion in a standard smooth ambient algebra, derived from
the same nonsingular-minor condition as the forward Jacobian criterion. Stacks Project
Definition 10.137.5 (tag 00T6) defines standard smoothness. Lemma 10.137.15 (tag 00TE)
characterizes smoothness at a prime of a polynomial relative global complete intersection.

The proof extends the presentation-free construction of
`Langlands.RingTheory.HypersurfaceJacobianSmooth` to several equations. For a formally smooth,
finitely presented `P` with a basis `b` of `Ω[P⁄R]` made of differentials and `f : Fin r → P`
whose coordinate matrix on `r` basis indices `e` has a unit determinant, the conormal map of
`S = P ⧸ (f)` is injective and `Ω[S⁄R]` is free on the images of the remaining basis vectors.

## Main results

- `isStandardSmoothOfRelativeDimension_quotient`: the quotient of `P` by `f`.
- `exists_isStandardSmoothOfRelativeDimension_quotient_of_basis`: the criterion with a nonzero minor
  modulo a prime.
- `exists_isStandardSmoothOfRelativeDimension_quotient_of_derivation`: the criterion when `r`
  derivations into a field have a nonsingular matrix of values on the `h_j`.
-/

universe u v

open scoped TensorProduct
open KaehlerDifferential

namespace Langlands.RingTheory.CompleteIntersectionJacobian

section Quotient

variable {R : Type*} {P : Type*} [CommRing R] [CommRing P] [Algebra R P]
variable {K : Type*} (b : Module.Basis K P Ω[P⁄R]) {r : ℕ} (f : Fin r → P)

/-- The matrix of the coordinates of the differentials `d f_j` at the basis indices `e i`. -/
noncomputable def coordMatrix (e : Fin r → K) : Matrix (Fin r) (Fin r) P :=
  Matrix.of fun i j => b.repr (D R P (f j)) (e i)

/-- In `S ⊗_P Ω[P⁄R]` with `S = P/(f)`, one has `1 ⊗ d(∑ t_j f_j) = ∑ t_j · (1 ⊗ df_j)`,
because the `f_j` vanish in `S`. -/
theorem tmul_D_sum (t : Fin r → P) :
    (1 : P ⧸ Ideal.span (Set.range f)) ⊗ₜ[P] D R P (∑ j, t j * f j) =
      ∑ j, (Ideal.Quotient.mk (Ideal.span (Set.range f)) (t j)) •
        ((1 : P ⧸ Ideal.span (Set.range f)) ⊗ₜ[P] D R P (f j)) := by
  rw [map_sum, TensorProduct.tmul_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  have hf : Ideal.Quotient.mk (Ideal.span (Set.range f)) (f j) = 0 :=
    Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨j, rfl⟩)
  rw [Derivation.leibniz, TensorProduct.tmul_add, ← TensorProduct.smul_tmul,
    ← TensorProduct.smul_tmul, TensorProduct.smul_tmul']
  simp only [Algebra.smul_def, mul_one, Ideal.Quotient.algebraMap_eq, hf,
    TensorProduct.zero_tmul, add_zero, Algebra.algebraMap_self, RingHom.id_apply]

/-- The kernel of `P → P/(f)` is `(f)`. -/
theorem ker_algebraMap_quotient :
    RingHom.ker (algebraMap P (P ⧸ Ideal.span (Set.range f))) = Ideal.span (Set.range f) := by
  rw [Ideal.Quotient.algebraMap_eq, Ideal.mk_ker]

/-- The coordinate at `k` of `1 ⊗ x` in the base change of `b` is the image of the coordinate
of `x`. -/
theorem basis_repr_one_tmul (x : Ω[P⁄R]) (k : K) :
    (Algebra.TensorProduct.basis (P ⧸ Ideal.span (Set.range f)) b).repr
        ((1 : P ⧸ Ideal.span (Set.range f)) ⊗ₜ[P] x) k =
      Ideal.Quotient.mk (Ideal.span (Set.range f)) (b.repr x k) := by
  simp [Algebra.TensorProduct.basis_repr_tmul]

/-- The coordinates of a combination of the `1 ⊗ df_j`. -/
theorem basis_repr_sum (t : Fin r → P) (k : K) :
    (Algebra.TensorProduct.basis (P ⧸ Ideal.span (Set.range f)) b).repr
        (∑ j, (Ideal.Quotient.mk (Ideal.span (Set.range f)) (t j)) •
          ((1 : P ⧸ Ideal.span (Set.range f)) ⊗ₜ[P] D R P (f j))) k =
      ∑ j, Ideal.Quotient.mk (Ideal.span (Set.range f)) (b.repr (D R P (f j)) k) *
        Ideal.Quotient.mk (Ideal.span (Set.range f)) (t j) := by
  simp only [map_sum, map_smul, Finsupp.coe_finsetSum, Finset.sum_apply, Finsupp.smul_apply,
    basis_repr_one_tmul, smul_eq_mul]
  exact Finset.sum_congr rfl fun j _ => mul_comm _ _

/-- Every element of the kernel of `S ⊗_P Ω[P⁄R] → Ω[S⁄R]`, for `S = P/(f)`, is a combination
of the `1 ⊗ df_j`. -/
theorem exists_eq_sum_of_mapBaseChange_eq_zero
    (x : (P ⧸ Ideal.span (Set.range f)) ⊗[P] Ω[P⁄R])
    (hx : mapBaseChange R P (P ⧸ Ideal.span (Set.range f)) x = 0) :
    ∃ t : Fin r → P, x = ∑ j, (Ideal.Quotient.mk (Ideal.span (Set.range f)) (t j)) •
      ((1 : P ⧸ Ideal.span (Set.range f)) ⊗ₜ[P] D R P (f j)) := by
  obtain ⟨y, rfl⟩ := (exact_kerCotangentToTensor_mapBaseChange R P
    (P ⧸ Ideal.span (Set.range f)) Ideal.Quotient.mk_surjective x).mp hx
  obtain ⟨⟨z, hz⟩, rfl⟩ := Ideal.toCotangent_surjective _ y
  rw [ker_algebraMap_quotient, Ideal.mem_span_range_iff_exists_fun] at hz
  obtain ⟨t, rfl⟩ := hz
  exact ⟨t, by rw [kerCotangentToTensor_toCotangent, tmul_D_sum]⟩

variable {f}

/-- A vector killed by a matrix with unit determinant is zero. -/
theorem eq_zero_of_sum_mul_eq_zero {S : Type*} [CommRing S] (U : Matrix (Fin r) (Fin r) S)
    (hU : IsUnit U.det) (v : Fin r → S) (hv : ∀ i, ∑ j, U i j * v j = 0) : v = 0 := by
  have h0 : U.mulVec v = 0 := funext fun i => hv i
  calc v = (U⁻¹ * U).mulVec v := by rw [Matrix.nonsing_inv_mul U hU, Matrix.one_mulVec]
    _ = 0 := by rw [← Matrix.mulVec_mulVec, h0, Matrix.mulVec_zero]

/-- The images in `S = P/(f)` of the entries of the coordinate matrix form a matrix with unit
determinant. -/
theorem isUnit_det_map (e : Fin r → K) (hU : IsUnit (coordMatrix b f e).det) :
    IsUnit ((coordMatrix b f e).map (Ideal.Quotient.mk (Ideal.span (Set.range f)))).det := by
  show IsUnit ((Ideal.Quotient.mk (Ideal.span (Set.range f))).mapMatrix (coordMatrix b f e)).det
  rw [← RingHom.map_det]
  exact hU.map _

/-- If the coordinate matrix of the `df_j` at the indices `e` has a unit determinant, the
conormal map `(f)/(f)² → S ⊗_P Ω[P⁄R]` of `S = P/(f)` is injective. -/
theorem kerCotangentToTensor_injective (e : Fin r → K)
    (hU : IsUnit (coordMatrix b f e).det) :
    Function.Injective (kerCotangentToTensor R P (P ⧸ Ideal.span (Set.range f))) := by
  rw [injective_iff_map_eq_zero]
  intro x hx
  obtain ⟨⟨y, hy⟩, rfl⟩ := Ideal.toCotangent_surjective _ x
  have hy' : y ∈ Ideal.span (Set.range f) := by rwa [ker_algebraMap_quotient] at hy
  obtain ⟨t, rfl⟩ := Ideal.mem_span_range_iff_exists_fun.mp hy'
  rw [kerCotangentToTensor_toCotangent, tmul_D_sum] at hx
  have ht := eq_zero_of_sum_mul_eq_zero _ (isUnit_det_map b e hU)
    (fun j => Ideal.Quotient.mk (Ideal.span (Set.range f)) (t j)) fun i => by
      have h0 := congrArg
        (fun z => (Algebra.TensorProduct.basis (P ⧸ Ideal.span (Set.range f)) b).repr z (e i)) hx
      simp only [basis_repr_sum, map_zero, Finsupp.coe_zero, Pi.zero_apply] at h0
      simpa [coordMatrix] using h0
  rw [Ideal.toCotangent_eq_zero]
  change ∑ j, t j * f j ∈ _
  rw [ker_algebraMap_quotient, pow_two]
  refine Ideal.sum_mem _ fun j _ => Ideal.mul_mem_mul ?_ (Ideal.subset_span ⟨j, rfl⟩)
  exact Ideal.Quotient.eq_zero_iff_mem.mp (congrFun ht j)

variable [Fintype K]

/-- If the coordinate matrix of the `df_j` at the injective indices `e` has a unit determinant,
then `Ω[S⁄R]` for `S = P/(f)` is free on the images of the basis vectors `b k` with `k` outside
the range of `e`. -/
theorem exists_basis_quotient (e : Fin r → K) (he : Function.Injective e)
    (hU : IsUnit (coordMatrix b f e).det) :
    ∃ b' : Module.Basis {k // k ∉ Set.range e} (P ⧸ Ideal.span (Set.range f))
        Ω[(P ⧸ Ideal.span (Set.range f))⁄R],
      ∀ k, b' k = map R R P (P ⧸ Ideal.span (Set.range f)) (b k) := by
  classical
  set S := P ⧸ Ideal.span (Set.range f)
  set c := Algebra.TensorProduct.basis S b
  set φ := mapBaseChange R P S
  set w : Fin r → S ⊗[P] Ω[P⁄R] := fun j => (1 : S) ⊗ₜ[P] D R P (f j)
  set Ū := (coordMatrix b f e).map (Ideal.Quotient.mk (Ideal.span (Set.range f)))
  have hŪ : IsUnit Ū.det := isUnit_det_map b e hU
  have hφc : ∀ k, φ (c k) = map R R P S (b k) := by
    intro k
    simp [φ, c, Algebra.TensorProduct.basis_apply]
  have hcw : ∀ i j, c.repr (w j) (e i) = Ū i j := by
    intro i j
    simp [w, c, Ū, coordMatrix]
    try rfl
  have hli : LinearIndependent S (φ ∘ (c ∘ Subtype.val : {k // k ∉ Set.range e} → _)) := by
    refine (c.linearIndependent.comp _ Subtype.val_injective).map ?_
    rw [Submodule.disjoint_def]
    intro x hxspan hxker
    obtain ⟨t, rfl⟩ := exists_eq_sum_of_mapBaseChange_eq_zero f x hxker
    have hle : ∀ i, Submodule.span S (Set.range (c ∘ Subtype.val : {k // k ∉ Set.range e} → _)) ≤
        LinearMap.ker ((Finsupp.lapply (e i)) ∘ₗ c.repr.toLinearMap) := by
      intro i
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      have hk : (k : K) ≠ e i := fun h => k.2 ⟨i, h.symm⟩
      simp [hk]
    have ht := eq_zero_of_sum_mul_eq_zero Ū hŪ
      (fun j => Ideal.Quotient.mk (Ideal.span (Set.range f)) (t j)) fun i => by
        have h0 := hle i hxspan
        simp only [LinearMap.mem_ker, LinearMap.coe_comp, LinearEquiv.coe_coe,
          Function.comp_apply, Finsupp.lapply_apply, map_sum, map_smul, smul_eq_mul] at h0
        refine Eq.trans ?_ h0
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [← hcw i j, mul_comm]
    have ht' : ∀ j, Ideal.Quotient.mk (Ideal.span (Set.range f)) (t j) = 0 := congrFun ht
    simp [ht']
  have hsp : ⊤ ≤ Submodule.span S
      (Set.range (φ ∘ (c ∘ Subtype.val : {k // k ∉ Set.range e} → _))) := by
    set N := Submodule.span S
      (Set.range (φ ∘ (c ∘ Subtype.val : {k // k ∉ Set.range e} → _)))
    have hmem : ∀ k, k ∉ Set.range e → φ (c k) ∈ N := fun k hk =>
      Submodule.subset_span ⟨⟨k, hk⟩, rfl⟩
    -- the relations `φ (w j) = 0`
    have hrel : ∀ j, ∑ i, Ū i j • φ (c (e i)) ∈ N := by
      intro j
      have hf0 : algebraMap P S (f j) = 0 := by
        rw [Ideal.Quotient.algebraMap_eq]
        exact Ideal.Quotient.eq_zero_iff_mem.mpr (Ideal.subset_span ⟨j, rfl⟩)
      have hw : φ (w j) = 0 := by
        simp [φ, w, hf0]
      rw [← c.sum_repr (w j), map_sum] at hw
      have hsplit := Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun k => k ∈ Set.range e) (fun k => φ (c.repr (w j) k • c k))
      have himage : Finset.univ.filter (fun k => k ∈ Set.range e) = Finset.univ.image e := by
        ext k
        simp [eq_comm]
      rw [himage, Finset.sum_image fun x _ y _ hxy => he hxy, hw] at hsplit
      have hrest : ∑ k ∈ Finset.univ.filter (fun k => k ∉ Set.range e),
          φ (c.repr (w j) k • c k) ∈ N := by
        refine Submodule.sum_mem _ fun k hk => ?_
        rw [map_smul]
        exact N.smul_mem _ (hmem k (Finset.mem_filter.mp hk).2)
      have heq : ∑ i, Ū i j • φ (c (e i)) =
          -∑ k ∈ Finset.univ.filter (fun k => k ∉ Set.range e), φ (c.repr (w j) k • c k) := by
        rw [eq_neg_iff_add_eq_zero, ← hsplit]
        congr 1
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [map_smul, hcw]
      rw [heq]
      exact N.neg_mem hrest
    have hk : ∀ i, φ (c (e i)) ∈ N := by
      intro i
      have hinv : Ū * Ū⁻¹ = 1 := Matrix.mul_nonsing_inv Ū hŪ
      have hexp : φ (c (e i)) = ∑ j, Ū⁻¹ j i • ∑ l, Ū l j • φ (c (e l)) := by
        simp only [Finset.smul_sum, smul_smul]
        rw [Finset.sum_comm]
        have h1 : ∀ l, ∑ j, Ū⁻¹ j i * Ū l j = (Ū * Ū⁻¹) l i := by
          intro l
          rw [Matrix.mul_apply]
          exact Finset.sum_congr rfl fun j _ => mul_comm _ _
        simp only [← Finset.sum_smul, h1, hinv, Matrix.one_apply, ite_smul, one_smul,
          zero_smul, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
      rw [hexp]
      exact Submodule.sum_mem _ fun j _ => N.smul_mem _ (hrel j)
    rintro x -
    obtain ⟨y, rfl⟩ := mapBaseChange_surjective R P S Ideal.Quotient.mk_surjective x
    have hle : Submodule.span S (Set.range c) ≤ N.comap φ := by
      rw [Submodule.span_le]
      rintro _ ⟨k, rfl⟩
      by_cases hke : k ∈ Set.range e
      · obtain ⟨i, rfl⟩ := hke
        exact hk i
      · exact hmem k hke
    exact hle (c.mem_span y)
  refine ⟨Module.Basis.mk hli hsp, fun k => ?_⟩
  rw [Module.Basis.mk_apply]
  exact hφc k

/-- Let `P` be a formally smooth, finitely presented `R`-algebra and `b` a basis of `Ω[P⁄R]`
consisting of `n + r` differentials. Let `f : Fin r → P` with `(f) ≠ P` whose coordinate
matrix at injective indices `e` has a unit determinant. Then `P/(f)` is standard smooth of
relative dimension `n` over `R`. -/
theorem isStandardSmoothOfRelativeDimension_quotient [Algebra.FormallySmooth R P]
    [Algebra.FinitePresentation R P] (hb : Set.range b ⊆ Set.range (D R P)) (e : Fin r → K)
    (he : Function.Injective e) (hU : IsUnit (coordMatrix b f e).det)
    (hne : Ideal.span (Set.range f) ≠ ⊤) (n : ℕ) (hn : Fintype.card K = n + r) :
    Algebra.IsStandardSmoothOfRelativeDimension n R (P ⧸ Ideal.span (Set.range f)) := by
  classical
  have : Algebra.FinitePresentation R (P ⧸ Ideal.span (Set.range f)) :=
    Algebra.FinitePresentation.quotient (Submodule.fg_span (Set.finite_range f))
  have : Subsingleton (Algebra.H1Cotangent R (P ⧸ Ideal.span (Set.range f))) :=
    (Algebra.FormallySmooth.kerCotangentToTensor_injective_iff (P := P)
      Ideal.Quotient.mk_surjective).mp (kerCotangentToTensor_injective b e hU)
  have : Nontrivial (P ⧸ Ideal.span (Set.range f)) := Ideal.Quotient.nontrivial_iff.mpr hne
  obtain ⟨b', hb'⟩ := exists_basis_quotient b e he hU
  have hrange : Set.range b' ⊆ Set.range (D R (P ⧸ Ideal.span (Set.range f))) := by
    rintro _ ⟨k, rfl⟩
    obtain ⟨x, hx⟩ := hb ⟨k, rfl⟩
    exact ⟨algebraMap P _ x, by rw [hb', ← hx, map_D]⟩
  have : Algebra.IsStandardSmooth R (P ⧸ Ideal.span (Set.range f)) :=
    Algebra.IsStandardSmooth.of_basis_kaehlerDifferential b' hrange
  rw [Algebra.IsStandardSmoothOfRelativeDimension.iff_of_isStandardSmooth, rank_eq_card_basis b']
  have hcard : Fintype.card {k // k ∉ Set.range e} = n := by
    have h1 := Fintype.card_subtype_compl (fun k => k ∈ Set.range e)
    have h2 : Fintype.card {k // k ∈ Set.range e} = r := by
      have := Set.card_range_of_injective he
      rw [Fintype.card_fin] at this
      convert this
    rw [h2, hn, Nat.add_sub_cancel] at h1
    convert h1
  rw [hcard]

end Quotient

section Main

/-- A sufficient Jacobian criterion in a standard smooth ambient algebra. Let `A` be standard
smooth over `R` of relative dimension `n + r`, let `b` be a basis of `Ω[A⁄R]` of differentials,
and let `h : Fin r → A` take values in a prime `q`. If the coordinate matrix of the `dh_j` on
the injective indices `e` has determinant outside `q`, then some localization `A_g ⧸ (h)`
with `g ∉ q` is standard smooth of relative dimension `n`. The proof takes `g` to be that
determinant. -/
theorem exists_isStandardSmoothOfRelativeDimension_quotient_of_basis {R : Type u} {A : Type v}
    [CommRing R] [CommRing A] [Algebra R A] (n r : ℕ)
    (hA : Algebra.IsStandardSmoothOfRelativeDimension (n + r) R A) {I : Type}
    (b : Module.Basis I A Ω[A⁄R]) (hb : Set.range b ⊆ Set.range (D R A)) (h : Fin r → A)
    (q : Ideal A) [q.IsPrime] (hq : ∀ j, h j ∈ q) (e : Fin r → I) (he : Function.Injective e)
    (hdet : (coordMatrix b h e).det ∉ q) :
    ∃ g : A, g ∉ q ∧ Algebra.IsStandardSmoothOfRelativeDimension n R
      (Localization.Away g ⧸ Ideal.span
        (Set.range fun j => algebraMap A (Localization.Away g) (h j))) := by
  classical
  have : Nontrivial A := ⟨⟨0, 1, fun h01 => Ideal.IsPrime.ne_top ‹q.IsPrime›
    ((Ideal.eq_top_iff_one q).mpr (h01 ▸ q.zero_mem))⟩⟩
  have : Algebra.IsStandardSmooth R A := hA.isStandardSmooth
  have : Finite I := Module.Finite.finite_basis b
  let : Fintype I := Fintype.ofFinite I
  have hcard : Fintype.card I = n + r := by
    have h1 := rank_eq_card_basis b
    rw [Algebra.IsStandardSmoothOfRelativeDimension.rank_kaehlerDifferential (R := R) (n + r)]
      at h1
    exact_mod_cast h1.symm
  set g := (coordMatrix b h e).det
  refine ⟨g, hdet, ?_⟩
  let b' := b.ofIsLocalizedModule (Localization.Away g) (Submonoid.powers g)
    (map R R A (Localization.Away g))
  have hb' : Set.range b' ⊆ Set.range (D R (Localization.Away g)) := by
    rintro _ ⟨k, rfl⟩
    obtain ⟨x, hx⟩ := hb ⟨k, rfl⟩
    refine ⟨algebraMap A _ x, ?_⟩
    rw [Module.Basis.ofIsLocalizedModule_apply, ← hx, map_D R R A (Localization.Away g)]
  have hmat : coordMatrix b' (fun j => algebraMap A (Localization.Away g) (h j)) e =
      (coordMatrix b h e).map (algebraMap A (Localization.Away g)) := by
    ext i j
    simp only [coordMatrix, Matrix.of_apply, Matrix.map_apply]
    rw [← map_D R R A (Localization.Away g), Module.Basis.ofIsLocalizedModule_repr_apply]
  have hunit : IsUnit (coordMatrix b' (fun j => algebraMap A (Localization.Away g) (h j)) e).det := by
    rw [hmat]
    show IsUnit ((algebraMap A (Localization.Away g)).mapMatrix (coordMatrix b h e)).det
    rw [← RingHom.map_det]
    exact IsLocalization.Away.algebraMap_isUnit g
  have hprime : (q.map (algebraMap A (Localization.Away g))).IsPrime :=
    IsLocalization.isPrime_of_isPrime_disjoint (Submonoid.powers g) _ q ‹_›
      ((Ideal.disjoint_powers_iff_notMem_of_isPrime g).mpr hdet)
  have hne : Ideal.span (Set.range fun j => algebraMap A (Localization.Away g) (h j)) ≠ ⊤ := by
    intro htop
    apply hprime.ne_top
    rw [eq_top_iff, ← htop, Ideal.span_le]
    rintro _ ⟨j, rfl⟩
    exact Ideal.mem_map_of_mem _ (hq j)
  exact isStandardSmoothOfRelativeDimension_quotient b' hb' e he hunit hne n hcard

/-- Over a field, if the columns of a `K × r` matrix are mapped to an invertible matrix by some
`r × K` matrix, then some `r` rows of it form an invertible matrix. -/
theorem exists_injective_det_submatrix_ne_zero {L : Type*} [Field L] {K : Type*} [Fintype K]
    {r : ℕ} (M : Matrix K (Fin r) L) (Δ : Matrix (Fin r) K L) (hdet : (Δ * M).det ≠ 0) :
    ∃ e : Fin r → K, Function.Injective e ∧ (M.submatrix e id).det ≠ 0 := by
  classical
  -- the rows of `M` span `L^r`
  have hspan : Submodule.span L (Set.range fun k => M k) = ⊤ := by
    have hunit : IsUnit (Δ * M) := (Matrix.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hdet)
    rw [eq_top_iff]
    rintro v -
    -- `v = vᵀ (Δ M)⁻¹ Δ M = ∑ k, (v (Δ M)⁻¹ Δ)_k • M k`
    have hv : v = Matrix.vecMul (Matrix.vecMul (Matrix.vecMul v (Δ * M)⁻¹) Δ) M := by
      rw [Matrix.vecMul_vecMul, Matrix.vecMul_vecMul,
        Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hunit), Matrix.vecMul_one]
    rw [hv]
    have : ∀ u : K → L, Matrix.vecMul u M = ∑ k, u k • M k := by
      intro u
      ext i
      simp [Matrix.vecMul, dotProduct, Finset.sum_apply, mul_comm]
    rw [this]
    exact Submodule.sum_mem _ fun k _ => Submodule.smul_mem _ _ (Submodule.subset_span ⟨k, rfl⟩)
  obtain ⟨κ, a, ha, hsp, hli⟩ := exists_linearIndependent' L (fun k => M k)
  rw [hspan] at hsp
  have hbasis := Module.Basis.mk hli hsp.ge
  have : Finite κ := Module.Finite.finite_basis hbasis
  let : Fintype κ := Fintype.ofFinite κ
  have hcardκ : Fintype.card κ = r := by
    have := Module.finrank_eq_card_basis hbasis
    simpa using this.symm
  let σ : Fin r ≃ κ := (Fintype.equivFinOfCardEq hcardκ).symm
  refine ⟨a ∘ σ, ha.comp σ.injective, ?_⟩
  have hli' : LinearIndependent L ((M.submatrix (a ∘ σ) id).row) := by
    have : (M.submatrix (a ∘ σ) id).row = (fun k => M k) ∘ a ∘ σ := by
      ext i j
      simp [Matrix.row, Matrix.submatrix]
    rw [this]
    exact hli.comp σ σ.injective
  exact (isUnit_iff_ne_zero.mp
    ((Matrix.isUnit_iff_isUnit_det _).mp (Matrix.linearIndependent_row_iff_isUnit.mp hli')))

/-- **The Jacobian criterion with point derivations.** Let `A` be a standard smooth
`R`-algebra of relative dimension `n + r`, `L` a field that is an `A`-algebra, and
`h : Fin r → A` vanishing in `L`. If `r` derivations `D_i : A → L` have a nonsingular matrix
`(D_i h_j)`, then `A_g ⧸ (h)` is standard smooth of relative dimension `n` over `R` for some
`g` that does not vanish in `L`. -/
theorem exists_isStandardSmoothOfRelativeDimension_quotient_of_derivation {R : Type u}
    {A : Type v} [CommRing R] [CommRing A] [Algebra R A] (n r : ℕ)
    (hA : Algebra.IsStandardSmoothOfRelativeDimension (n + r) R A) {L : Type*} [Field L]
    [Algebra A L] [Algebra R L] [IsScalarTower R A L] (h : Fin r → A)
    (hh : ∀ j, algebraMap A L (h j) = 0) (Dr : Fin r → Derivation R A L)
    (hD : (Matrix.of fun i j => Dr i (h j)).det ≠ 0) :
    ∃ g : A, algebraMap A L g ≠ 0 ∧ Algebra.IsStandardSmoothOfRelativeDimension n R
      (Localization.Away g ⧸ Ideal.span
        (Set.range fun j => algebraMap A (Localization.Away g) (h j))) := by
  classical
  have : Nontrivial A := (algebraMap A L).domain_nontrivial
  have : Algebra.IsStandardSmooth R A := hA.isStandardSmooth
  obtain ⟨-, I, b, hb⟩ :=
    (Algebra.IsStandardSmooth.iff_exists_basis_kaehlerDifferential (R := R) (S := A)).mp this
  have : Finite I := Module.Finite.finite_basis b
  let : Fintype I := Fintype.ofFinite I
  let q : Ideal A := RingHom.ker (algebraMap A L)
  have : q.IsPrime := RingHom.ker_isPrime _
  -- the matrix of values factors through the coordinates of the differentials
  let M : Matrix I (Fin r) L := Matrix.of fun k j => algebraMap A L (b.repr (D R A (h j)) k)
  let Δ : Matrix (Fin r) I L := Matrix.of fun i k => (Dr i).liftKaehlerDifferential (b k)
  have hfac : (Matrix.of fun i j => Dr i (h j)) = Δ * M := by
    ext i j
    simp only [Matrix.of_apply, Matrix.mul_apply, M, Δ]
    rw [← Derivation.liftKaehlerDifferential_comp_D (Dr i) (h j)]
    conv_lhs => rw [← b.sum_repr (D R A (h j))]
    rw [map_sum]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [LinearMap.map_smul, Algebra.smul_def, mul_comm]
  rw [hfac] at hD
  obtain ⟨e, he, hdet⟩ := exists_injective_det_submatrix_ne_zero M Δ hD
  have hdetq : (coordMatrix b h e).det ∉ q := by
    rw [RingHom.mem_ker, RingHom.map_det]
    have hsub : (algebraMap A L).mapMatrix (coordMatrix b h e) = M.submatrix e id := by
      ext i j
      simp [coordMatrix, M]
    rw [hsub]
    exact hdet
  obtain ⟨g, hg, hsm⟩ := exists_isStandardSmoothOfRelativeDimension_quotient_of_basis n r hA b hb
    h q (fun j => hh j) e he hdetq
  exact ⟨g, hg, hsm⟩

end Main

end Langlands.RingTheory.CompleteIntersectionJacobian
