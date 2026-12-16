import Langlands.CommutativeAlgebra.GradedRegularSubalgebraPolynomialStatement
import Mathlib.RingTheory.GradedAlgebra.Basic
import StacksFrontier.RingTheory.KrullDimension.IntegralExtension
import Mathlib.RingTheory.Ideal.Height
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
import Mathlib.LinearAlgebra.Dimension.Finite

/-! # Homogeneous polynomial presentations of regular graded subalgebras -/

universe u

open MvPolynomial

namespace Langlands.CommutativeAlgebra.GradedRegularSubalgebraPolynomial

section Components

attribute [local instance] MvPolynomial.gradedAlgebra

variable {σ R : Type*} [CommSemiring R]

/-- The degree-`d` component of `b * t` for `t` homogeneous of degree `e ≤ d`. -/
theorem homogeneousComponent_mul_of_le {b t : MvPolynomial σ R} {e d : ℕ}
    (ht : t.IsHomogeneous e) (h : e ≤ d) :
    homogeneousComponent d (b * t) = homogeneousComponent (d - e) b * t := by
  rw [← decomposition.decompose'_apply, ← decomposition.decompose'_apply]
  exact DirectSum.coe_decompose_mul_of_right_mem_of_le (homogeneousSubmodule σ R)
    ((mem_homogeneousSubmodule e t).2 ht) h

/-- The degree-`d` component of `b * t` vanishes for `t` homogeneous of degree `e > d`. -/
theorem homogeneousComponent_mul_of_not_le {b t : MvPolynomial σ R} {e d : ℕ}
    (ht : t.IsHomogeneous e) (h : ¬ e ≤ d) :
    homogeneousComponent d (b * t) = 0 := by
  rw [← decomposition.decompose'_apply]
  exact DirectSum.coe_decompose_mul_of_right_mem_of_not_le (homogeneousSubmodule σ R)
    ((mem_homogeneousSubmodule e t).2 ht) h

end Components

section Dimension

/-- The Krull dimension of a polynomial ring in `n` variables over a field. -/
theorem ringKrullDim_mvPolynomial_fin (k : Type*) [Field k] (n : ℕ) :
    ringKrullDim (MvPolynomial (Fin n) k) = n := by
  rw [MvPolynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field, zero_add,
    ENat.card_eq_coe_fintype_card, Fintype.card_fin]
  rfl

end Dimension

section Cotangent

variable {R : Type*} [CommRing R]

/-- Let `m` be a maximal ideal of `R` with `R_m` a regular local ring. If `f₁, …, f_r ∈ m` are such
that `∑ aᵢ fᵢ ∈ m²` forces every `aᵢ ∈ m`, then their images in the cotangent space of `R_m` are
linearly independent over the residue field, so `r ≤ ht m`. -/
theorem card_le_height {m : Ideal R} [m.IsMaximal] [IsRegularLocalRing (Localization.AtPrime m)]
    {r : ℕ} (f : Fin r → R) (hfm : ∀ i, f i ∈ m)
    (hind : ∀ a : Fin r → R, ∑ i, a i * f i ∈ m ^ 2 → ∀ i, a i ∈ m) :
    (r : WithBot ℕ∞) ≤ m.height := by
  have hmemL : ∀ i, algebraMap R (Localization.AtPrime m) (f i) ∈
      IsLocalRing.maximalIdeal (Localization.AtPrime m) := fun i =>
    (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime m) m (f i)).2 (hfm i)
  let v : Fin r → IsLocalRing.CotangentSpace (Localization.AtPrime m) := fun i =>
    IsLocalRing.toCotangentSpace _ ⟨_, hmemL i⟩
  have hli : LinearIndependent (IsLocalRing.ResidueField (Localization.AtPrime m)) v := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    choose a ha using fun i => Ideal.algebraMap_residueField_surjective m (g i)
    have hga : ∀ i, g i = IsLocalRing.residue (Localization.AtPrime m)
        (algebraMap R (Localization.AtPrime m) (a i)) := fun i => by
      rw [← ha i, IsScalarTower.algebraMap_apply R (Localization.AtPrime m) m.ResidueField,
        IsLocalRing.ResidueField.algebraMap_eq]
    have hcoe : ((∑ i, algebraMap R (Localization.AtPrime m) (a i) •
        (⟨_, hmemL i⟩ : IsLocalRing.maximalIdeal (Localization.AtPrime m)) :
          IsLocalRing.maximalIdeal (Localization.AtPrime m)) : Localization.AtPrime m) =
        algebraMap R (Localization.AtPrime m) (∑ i, a i * f i) := by
      rw [Submodule.coe_sum, map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [Submodule.coe_smul, smul_eq_mul, map_mul]
    have hv : ∑ i, g i • v i = IsLocalRing.toCotangentSpace _
        (∑ i, algebraMap R (Localization.AtPrime m) (a i) • ⟨_, hmemL i⟩) := by
      rw [map_sum]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [map_smulₛₗ, hga]
    rw [hv, IsLocalRing.toCotangentSpace_apply, Ideal.toCotangent_eq_zero, hcoe] at hg
    have hsum : ∑ i, a i * f i ∈ m ^ 2 := by
      rw [← IsLocalization.AtPrime.under_maximalIdeal_pow m (Localization.AtPrime m) 2]
      exact hg
    rw [hga, IsLocalRing.residue_eq_zero_iff]
    exact (IsLocalization.AtPrime.to_map_mem_maximal_iff (Localization.AtPrime m) m (a i)).2
      (hind a hsum i)
  have h1 := hli.fintype_card_le_finrank
  rw [Fintype.card_fin] at h1
  calc (r : WithBot ℕ∞)
      ≤ (Module.finrank (IsLocalRing.ResidueField (Localization.AtPrime m))
          (IsLocalRing.CotangentSpace (Localization.AtPrime m)) : WithBot ℕ∞) := by
        exact_mod_cast h1
    _ = ringKrullDim (Localization.AtPrime m) := by
        exact (IsRegularLocalRing.iff_finrank_cotangentSpace _).mp inferInstance
    _ = m.height := IsLocalization.AtPrime.ringKrullDim_eq_height m _

end Cotangent

section Augmentation

variable {k : Type u} [Field k] {n : ℕ}

/-- The augmentation ideal consists of the elements of `A` with zero constant term. -/
noncomputable def augIdeal (A : Subalgebra k (MvPolynomial (Fin n) k)) : Ideal A :=
  RingHom.ker ((constantCoeff : MvPolynomial (Fin n) k →+* k).comp A.val.toRingHom)

theorem mem_augIdeal {A : Subalgebra k (MvPolynomial (Fin n) k)} {a : A} :
    a ∈ augIdeal A ↔ constantCoeff (a : MvPolynomial (Fin n) k) = 0 :=
  RingHom.mem_ker

theorem augIdeal_isMaximal (A : Subalgebra k (MvPolynomial (Fin n) k)) :
    (augIdeal A).IsMaximal := by
  refine RingHom.ker_isMaximal_of_surjective _ fun c => ⟨algebraMap k A c, ?_⟩
  simp [MvPolynomial.algebraMap_eq]

theorem mem_augIdeal_of_isHomogeneous {A : Subalgebra k (MvPolynomial (Fin n) k)} {a : A}
    {d : ℕ} (ha : (a : MvPolynomial (Fin n) k).IsHomogeneous d) (hd : 0 < d) :
    a ∈ augIdeal A := by
  rw [mem_augIdeal, constantCoeff_eq]
  exact ha.coeff_eq_zero (by simpa using hd.ne)

variable {A : Subalgebra k (MvPolynomial (Fin n) k)}
  (hA : ∀ (d : ℕ) (f : MvPolynomial (Fin n) k), f ∈ A → homogeneousComponent d f ∈ A)

/-- The degree-`d` homogeneous component of an element of `A`, as an element of `A`. -/
noncomputable def compA (d : ℕ) : A →ₗ[k] A where
  toFun a := ⟨homogeneousComponent d (a : MvPolynomial (Fin n) k), hA d _ a.2⟩
  map_add' a b := Subtype.ext (map_add (homogeneousComponent d) (a : MvPolynomial (Fin n) k) b)
  map_smul' c a :=
    Subtype.ext (map_smul (homogeneousComponent d) c (a : MvPolynomial (Fin n) k))

theorem coe_compA (d : ℕ) (a : A) :
    (compA hA d a : MvPolynomial (Fin n) k) = homogeneousComponent d (a : MvPolynomial (Fin n) k) :=
  rfl

theorem compA_mul_eq {t : A} {e : ℕ} (ht : (t : MvPolynomial (Fin n) k).IsHomogeneous e)
    (b : A) (d : ℕ) :
    compA hA d (b * t) = if e ≤ d then compA hA (d - e) b * t else 0 := by
  apply Subtype.ext
  split_ifs with h
  · exact homogeneousComponent_mul_of_le ht h
  · exact homogeneousComponent_mul_of_not_le ht h

theorem eq_sum_compA (a : A) :
    a = ∑ j ∈ Finset.range ((a : MvPolynomial (Fin n) k).totalDegree + 1), compA hA j a := by
  apply Subtype.ext
  rw [AddSubmonoidClass.coe_finsetSum]
  exact (sum_homogeneousComponent _).symm

end Augmentation

section Generators

variable {k : Type u} [Field k] {n : ℕ}

/-- `A` has `r` homogeneous elements of positive degree that generate its augmentation ideal. -/
def HasGens (A : Subalgebra k (MvPolynomial (Fin n) k)) (r : ℕ) : Prop :=
  ∃ (f : Fin r → A) (deg : Fin r → ℕ),
    (∀ i, 0 < deg i ∧ (f i : MvPolynomial (Fin n) k).IsHomogeneous (deg i)) ∧
      Ideal.span (Set.range f) = augIdeal A

variable {A : Subalgebra k (MvPolynomial (Fin n) k)}
  (hA : ∀ (d : ℕ) (f : MvPolynomial (Fin n) k), f ∈ A → homogeneousComponent d f ∈ A)

theorem hasGens_of_fintype {ι : Type*} [Fintype ι] (g : ι → A) (dg : ι → ℕ)
    (hg : ∀ i, 0 < dg i ∧ (g i : MvPolynomial (Fin n) k).IsHomogeneous (dg i))
    (hspan : Ideal.span (Set.range g) = augIdeal A) : HasGens A (Fintype.card ι) := by
  let e := Fintype.equivFin ι
  refine ⟨g ∘ e.symm, dg ∘ e.symm, fun i => hg _, ?_⟩
  rw [e.symm.surjective.range_comp, hspan]

include hA in
/-- For Noetherian `A`, the positive-degree components of a finite generating set of the
augmentation ideal give a finite homogeneous generating family for that ideal. -/
theorem exists_hasGens [IsNoetherianRing A] : ∃ r, HasGens A r := by
  obtain ⟨T, hT⟩ := (IsNoetherian.noetherian (augIdeal A) : (augIdeal A).FG)
  let D : T → ℕ := fun t => ((t : A) : MvPolynomial (Fin n) k).totalDegree
  let g : (Σ t : T, Fin (D t)) → A := fun p => compA hA (p.2 + 1) p.1
  refine ⟨_, hasGens_of_fintype g (fun p => p.2 + 1)
    (fun p => ⟨Nat.succ_pos _, homogeneousComponent_isHomogeneous _ _⟩) ?_⟩
  apply le_antisymm
  · refine Ideal.span_le.2 (Set.range_subset_iff.2 fun p => ?_)
    exact mem_augIdeal_of_isHomogeneous (homogeneousComponent_isHomogeneous _ _) (Nat.succ_pos _)
  · rw [← hT]
    refine Ideal.span_le.2 fun t ht => ?_
    have htm : t ∈ augIdeal A := hT ▸ Ideal.subset_span ht
    have heq : t = ∑ i : Fin (D ⟨t, ht⟩), g ⟨⟨t, ht⟩, i⟩ := by
      apply Subtype.ext
      rw [AddSubmonoidClass.coe_finsetSum]
      conv_lhs => rw [← sum_homogeneousComponent (t : MvPolynomial (Fin n) k)]
      rw [Finset.sum_range_succ', homogeneousComponent_zero, ← constantCoeff_eq,
        mem_augIdeal.1 htm, C_0, add_zero, ← Fin.sum_univ_eq_sum_range]
      rfl
    rw [heq]
    exact Ideal.sum_mem _ fun i _ => Ideal.subset_span ⟨⟨⟨t, ht⟩, i⟩, rfl⟩

include hA in
/-- Every homogeneous element of `A` belongs to the subalgebra generated by any family of
positive-degree homogeneous generators of the augmentation ideal. -/
theorem mem_adjoin_of_isHomogeneous {r : ℕ} {f : Fin r → A} {deg : Fin r → ℕ}
    (hf : ∀ i, 0 < deg i ∧ (f i : MvPolynomial (Fin n) k).IsHomogeneous (deg i))
    (hspan : Ideal.span (Set.range f) = augIdeal A) (d : ℕ) :
    ∀ a : A, (a : MvPolynomial (Fin n) k).IsHomogeneous d →
      a ∈ Algebra.adjoin k (Set.range f) := by
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro a ha
  rcases Nat.eq_zero_or_pos d with rfl | hd
  · have h0 : a = algebraMap k A ((a : MvPolynomial (Fin n) k).coeff 0) := by
      apply Subtype.ext
      calc (a : MvPolynomial (Fin n) k)
          = homogeneousComponent 0 (a : MvPolynomial (Fin n) k) :=
            (homogeneousComponent_eq_self ha).symm
        _ = C ((a : MvPolynomial (Fin n) k).coeff 0) := homogeneousComponent_zero _
        _ = _ := by simp [MvPolynomial.algebraMap_eq]
    rw [h0]
    exact Subalgebra.algebraMap_mem _ _
  · have hm : a ∈ Ideal.span (Set.range f) := hspan ▸ mem_augIdeal_of_isHomogeneous ha hd
    obtain ⟨c, hc⟩ := (Submodule.mem_span_range_iff_exists_fun _).1 hm
    have key : a = ∑ i, compA hA d (c i * f i) := by
      calc a = compA hA d a := Subtype.ext (homogeneousComponent_eq_self ha).symm
        _ = compA hA d (∑ i, c i • f i) := by rw [hc]
        _ = ∑ i, compA hA d (c i * f i) := by simp only [smul_eq_mul, map_sum]
    rw [key]
    refine Subalgebra.sum_mem _ fun i _ => ?_
    rw [compA_mul_eq hA (hf i).2]
    split_ifs with h
    · refine Subalgebra.mul_mem _ (ih _ ?_ _ (homogeneousComponent_isHomogeneous _ _))
        (Algebra.subset_adjoin ⟨i, rfl⟩)
      have := (hf i).1
      omega
    · exact Subalgebra.zero_mem _

include hA in
theorem adjoin_eq_top {r : ℕ} {f : Fin r → A} {deg : Fin r → ℕ}
    (hf : ∀ i, 0 < deg i ∧ (f i : MvPolynomial (Fin n) k).IsHomogeneous (deg i))
    (hspan : Ideal.span (Set.range f) = augIdeal A) :
    Algebra.adjoin k (Set.range f) = ⊤ := by
  refine eq_top_iff.2 fun a _ => ?_
  rw [eq_sum_compA hA a]
  exact Subalgebra.sum_mem _ fun j _ =>
    mem_adjoin_of_isHomogeneous hA hf hspan j _ (homogeneousComponent_isHomogeneous _ _)

include hA in
/-- A relation `∑ bᵢ fᵢ = 0` among homogeneous generators in which some `bᵢ₀` has nonzero
constant term makes `fᵢ₀` redundant. -/
theorem hasGens_of_relation {r : ℕ} {f : Fin (r + 1) → A} {deg : Fin (r + 1) → ℕ}
    (hf : ∀ i, 0 < deg i ∧ (f i : MvPolynomial (Fin n) k).IsHomogeneous (deg i))
    (hspan : Ideal.span (Set.range f) = augIdeal A) {b : Fin (r + 1) → A}
    (hb : ∑ i, b i * f i = 0) {i₀ : Fin (r + 1)} (hi₀ : b i₀ ∉ augIdeal A) : HasGens A r := by
  set J := Ideal.span (Set.range (f ∘ i₀.succAbove))
  set c := constantCoeff (b i₀ : MvPolynomial (Fin n) k)
  have hc : c ≠ 0 := fun h => hi₀ (mem_augIdeal.2 h)
  have h0 : ∑ i, compA hA (deg i₀) (b i * f i) = 0 := by rw [← map_sum, hb, map_zero]
  rw [Fin.sum_univ_succAbove _ i₀] at h0
  have h1 : compA hA (deg i₀) (b i₀ * f i₀) = algebraMap k A c * f i₀ := by
    simp only [compA_mul_eq hA (hf i₀).2, le_refl, ↓reduceIte, Nat.sub_self]
    congr 1
    apply Subtype.ext
    simp [coe_compA, MvPolynomial.algebraMap_eq, c, constantCoeff_eq]
  have h2 : ∑ j, compA hA (deg i₀) (b (i₀.succAbove j) * f (i₀.succAbove j)) ∈ J := by
    refine Ideal.sum_mem _ fun j _ => ?_
    rw [compA_mul_eq hA (hf _).2]
    split_ifs
    · exact J.mul_mem_left _ (Ideal.subset_span ⟨j, rfl⟩)
    · exact J.zero_mem
  have h3 : algebraMap k A c * f i₀ ∈ J := by
    rw [h1] at h0
    rw [eq_neg_of_add_eq_zero_left h0]
    exact J.neg_mem h2
  have hmem : f i₀ ∈ J := by
    have : f i₀ = algebraMap k A c⁻¹ * (algebraMap k A c * f i₀) := by
      rw [← mul_assoc, ← map_mul, inv_mul_cancel₀ hc, map_one, one_mul]
    rw [this]
    exact J.mul_mem_left _ h3
  refine ⟨f ∘ i₀.succAbove, deg ∘ i₀.succAbove, fun j => hf _, ?_⟩
  rw [← hspan]
  apply le_antisymm
  · exact Ideal.span_mono (Set.range_comp_subset_range _ _)
  · refine Ideal.span_le.2 (Set.range_subset_iff.2 fun i => ?_)
    by_cases h : i = i₀
    · subst h
      exact hmem
    · obtain ⟨j, rfl⟩ := Fin.exists_succAbove_eq h
      exact Ideal.subset_span ⟨j, rfl⟩

include hA in
/-- For a family of homogeneous generators of minimal length, a combination `∑ aᵢ fᵢ` lying in
the square of the augmentation ideal has all coefficients in the augmentation ideal. -/
theorem mem_augIdeal_of_sum_mem_sq {r : ℕ} {f : Fin r → A} {deg : Fin r → ℕ}
    (hf : ∀ i, 0 < deg i ∧ (f i : MvPolynomial (Fin n) k).IsHomogeneous (deg i))
    (hspan : Ideal.span (Set.range f) = augIdeal A) (hmin : ∀ r' < r, ¬ HasGens A r')
    {a : Fin r → A} (ha : ∑ i, a i * f i ∈ augIdeal A ^ 2) (i : Fin r) :
    a i ∈ augIdeal A := by
  by_contra hi
  have hsq : augIdeal A ^ 2 = augIdeal A • Submodule.span A (Set.range f) := by
    rw [Ideal.smul_eq_mul, pow_two]
    exact congrArg (augIdeal A * ·) hspan.symm
  rw [hsq, Submodule.mem_ideal_smul_span_iff_exists_sum] at ha
  obtain ⟨y, hy, hya⟩ := ha
  rw [Finsupp.sum_fintype y (fun i c => c • f i) (fun _ => zero_smul _ _)] at hya
  have hb : ∑ j, (a j - y j) * f j = 0 := by
    simp only [sub_mul, Finset.sum_sub_distrib]
    rw [← hya]
    simp only [smul_eq_mul, sub_self]
  have hbi : a i - y i ∉ augIdeal A := fun h => hi (by simpa using add_mem h (hy i))
  cases r with
  | zero => exact i.elim0
  | succ r' => exact hmin r' (Nat.lt_succ_self r') (hasGens_of_relation hA hf hspan hb hbi)

include hA in
/-- The number of elements of a minimal family of homogeneous generators of the augmentation ideal
is at most the Krull dimension of `A`. -/
theorem card_le_ringKrullDim [IsRegularRing A] {r : ℕ} {f : Fin r → A} {deg : Fin r → ℕ}
    (hf : ∀ i, 0 < deg i ∧ (f i : MvPolynomial (Fin n) k).IsHomogeneous (deg i))
    (hspan : Ideal.span (Set.range f) = augIdeal A) (hmin : ∀ r' < r, ¬ HasGens A r') :
    (r : WithBot ℕ∞) ≤ ringKrullDim A := by
  have := augIdeal_isMaximal A
  have hfm : ∀ i, f i ∈ augIdeal A := fun i => by
    rw [← hspan]
    exact Ideal.subset_span ⟨i, rfl⟩
  exact (card_le_height f hfm fun a ha i => mem_augIdeal_of_sum_mem_sq hA hf hspan hmin ha i).trans
    (Ideal.height_le_ringKrullDim_of_ne_top (Ideal.IsMaximal.ne_top inferInstance))

include hA in
/-- A homogeneous generating family of least length for the augmentation ideal yields a
polynomial presentation of `A` on `n` homogeneous generators of positive degree. -/
theorem exists_algEquiv_of_minimal [IsRegularRing A]
    [Module.Finite A (MvPolynomial (Fin n) k)] {r : ℕ} {f : Fin r → A} {deg : Fin r → ℕ}
    (hf : ∀ i, 0 < deg i ∧ (f i : MvPolynomial (Fin n) k).IsHomogeneous (deg i))
    (hspan : Ideal.span (Set.range f) = augIdeal A) (hmin : ∀ r' < r, ¬ HasGens A r') :
    ∃ (e : MvPolynomial (Fin n) k ≃ₐ[k] A) (d : Fin n → ℕ),
      ∀ i, 0 < d i ∧ MvPolynomial.IsHomogeneous (e (MvPolynomial.X i)).val (d i) := by
  have hdimA : ringKrullDim A = n := by
    have : Algebra.IsIntegral A (MvPolynomial (Fin n) k) := Algebra.IsIntegral.of_finite _ _
    have : FaithfulSMul A (MvPolynomial (Fin n) k) :=
      (faithfulSMul_iff_algebraMap_injective A _).2 Subtype.val_injective
    rw [Algebra.IsIntegral.ringKrullDim_eq A (MvPolynomial (Fin n) k),
      ringKrullDim_mvPolynomial_fin]
  have hsurj : Function.Surjective (aeval f : MvPolynomial (Fin r) k →ₐ[k] A) := by
    rw [← AlgHom.range_eq_top, ← Algebra.adjoin_range_eq_range_aeval]
    exact adjoin_eq_top hA hf hspan
  have hle : (r : WithBot ℕ∞) ≤ n := hdimA ▸ card_le_ringKrullDim hA hf hspan hmin
  have hinj : Function.Injective (aeval f : MvPolynomial (Fin r) k →ₐ[k] A) := by
    rw [injective_iff_map_eq_zero]
    intro p hp
    by_contra hp0
    have h := ringKrullDim_succ_le_of_surjective (aeval f).toRingHom hsurj
      (mem_nonZeroDivisors_of_ne_zero hp0) hp
    rw [hdimA, ringKrullDim_mvPolynomial_fin] at h
    have h' : ((n + 1 : ℕ) : WithBot ℕ∞) ≤ n := by exact_mod_cast h.trans hle
    have : n + 1 ≤ n := by exact_mod_cast h'
    omega
  let e := AlgEquiv.ofBijective (aeval f : MvPolynomial (Fin r) k →ₐ[k] A) ⟨hinj, hsurj⟩
  have hrn : r = n := by
    have h := ringKrullDim_eq_of_ringEquiv e.toRingEquiv
    rw [ringKrullDim_mvPolynomial_fin, hdimA] at h
    exact_mod_cast h
  subst hrn
  refine ⟨e, deg, fun i => ?_⟩
  have he : e (X i) = f i := aeval_X f i
  rw [he]
  exact hf i

end Generators

end Langlands.CommutativeAlgebra.GradedRegularSubalgebraPolynomial

namespace Langlands.CommutativeAlgebra

open GradedRegularSubalgebraPolynomial in
/-- A regular graded `k`-subalgebra of `k[X₀, …, Xₙ₋₁]` over which the polynomial ring is a finite
module is a polynomial algebra on `n` homogeneous generators of positive degree. -/
theorem gradedRegularSubalgebraPolynomial : GradedRegularSubalgebraPolynomialStatement.{u} := by
  intro k _ n A hA hreg hfin
  classical
  have hex : ∃ r, HasGens A r := exists_hasGens hA
  obtain ⟨f, deg, hf, hspan⟩ := Nat.find_spec hex
  exact exists_algEquiv_of_minimal hA hf hspan fun r' hr' => Nat.find_min hex hr'

end Langlands.CommutativeAlgebra
