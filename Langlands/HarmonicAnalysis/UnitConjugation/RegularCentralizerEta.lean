import Langlands.HarmonicAnalysis.UnitConjugation.IdempotentCentralizer
import Langlands.HarmonicAnalysis.UnitConjugation.OrbitalDistribution
import Langlands.HarmonicAnalysis.UnitConjugation.RegularSet
import Mathlib.FieldTheory.IsAlgClosed.Spectrum
import Mathlib.LinearAlgebra.Charpoly.BaseChange
import Mathlib.RingTheory.Artinian.Module

/-! # Harish-Chandra's `η` on a commutative centralizer with an invariant complement -/

noncomputable section

namespace Langlands.HarmonicAnalysis.UnitConjugation

open Polynomial Module

universe u v

variable (F : Type u) [Field F] {A : Type v} [Ring A] [Algebra F A] [FiniteDimensional F A]

section Spectrum

/-- An element of a finite-dimensional algebra has finitely many spectral values: they are roots
of its minimal polynomial. -/
theorem finite_spectrum_of_finiteDimensional (x : A) : (spectrum F x).Finite := by
  classical
  nontriviality A
  have hp0 : minpoly F x ≠ 0 := minpoly.ne_zero (IsIntegral.of_finite F x)
  refine (minpoly F x).roots.toFinset.finite_toSet.subset fun k hk => ?_
  have h := spectrum.subset_polynomial_aeval x (minpoly F x) ⟨k, hk, rfl⟩
  rw [minpoly.aeval, spectrum.zero_eq, Set.mem_singleton_iff] at h
  rw [Finset.mem_coe, Multiset.mem_toFinset, mem_roots hp0]
  exact h

/-- Over an infinite field, every element of a finite-dimensional algebra becomes a unit after
adding a suitable scalar. -/
theorem exists_isUnit_add_algebraMap [Infinite F] (x : A) :
    ∃ c : F, IsUnit (x + algebraMap F A c) := by
  obtain ⟨t, ht⟩ := (finite_spectrum_of_finiteDimensional F x).infinite_compl.nonempty
  rw [Set.mem_compl_iff, spectrum.mem_iff, not_not] at ht
  refine ⟨-t, ?_⟩
  have h : x + algebraMap F A (-t) = -(algebraMap F A t - x) := by
    rw [map_neg]
    abel
  rw [h]
  exact ht.neg

omit [FiniteDimensional F A] in
/-- Adding a scalar does not change the centralizer. -/
theorem centralizer_add_algebraMap (x : A) (c : F) :
    Subalgebra.centralizer F ({x + algebraMap F A c} : Set A) =
      Subalgebra.centralizer F ({x} : Set A) := by
  ext y
  simp only [Subalgebra.mem_centralizer_iff, Set.mem_singleton_iff, forall_eq]
  constructor
  · intro h
    have h' : x * y + algebraMap F A c * y = y * x + y * algebraMap F A c := by
      rw [← add_mul, ← mul_add]
      exact h
    rw [Algebra.commutes] at h'
    exact (add_right_cancel h').symm.symm
  · intro h
    rw [add_mul, mul_add, h, Algebra.commutes]

omit [FiniteDimensional F A] in
/-- The conjugation centralizer of `x` is the centralizer of the unit `x + c`. -/
theorem conjugationCentralizer_eq_centralizer (x : A) (c : F) (u : Aˣ)
    (hu : (u : A) = x + algebraMap F A c) :
    conjugationCentralizer x = Subgroup.centralizer ({u} : Set Aˣ) := by
  ext g
  rw [mem_conjugationCentralizer_iff, Subgroup.mem_centralizer_singleton_iff]
  constructor
  · intro h
    apply Units.ext
    simp only [Units.val_mul, hu, mul_add, add_mul, Algebra.commutes, h]
  · intro h
    have h' := congrArg Units.val h
    simp only [Units.val_mul, hu, mul_add, add_mul, Algebra.commutes] at h'
    exact add_right_cancel h'

end Spectrum

section Roots

/-- In a reduced commutative finite-dimensional algebra over a field, a nonzero polynomial has
finitely many roots: the algebra is a finite product of fields. -/
theorem finite_setOf_aeval_eq_zero {C : Type v} [CommRing C] [Algebra F C] [FiniteDimensional F C]
    [IsReduced C] {p : F[X]} (hp : p ≠ 0) : {c : C | aeval c p = 0}.Finite := by
  have : IsArtinianRing C := IsArtinianRing.of_finite F C
  let e := IsArtinianRing.equivPi C
  let r : (I : MaximalSpectrum C) → Set (C ⧸ I.asIdeal) := fun I => p.rootSet (C ⧸ I.asIdeal)
  have hr (I : MaximalSpectrum C) : (r I).Finite := by
    have := I.isMaximal
    let : Field (C ⧸ I.asIdeal) := Ideal.Quotient.field I.asIdeal
    exact p.rootSet_finite (C ⧸ I.asIdeal)
  have hfin : (Set.pi Set.univ r).Finite := Set.Finite.pi fun I => hr I
  refine Set.Finite.of_finite_image (f := e) (hfin.subset ?_) e.injective.injOn
  rintro _ ⟨c, hc, rfl⟩ I -
  have := I.isMaximal
  let : Field (C ⧸ I.asIdeal) := Ideal.Quotient.field I.asIdeal
  change e c I ∈ p.rootSet (C ⧸ I.asIdeal)
  rw [IsArtinianRing.equivPi_apply, mem_rootSet]
  refine ⟨hp, ?_⟩
  have h := congrArg (Ideal.Quotient.mkₐ F I.asIdeal) (show aeval c p = 0 from hc)
  rw [← aeval_algHom_apply, map_zero] at h
  exact h

end Roots

section Eta

/-- If `y` lies in a commutative subalgebra `C` with an `ad y`-stable complement `V`, and
`finrank F C` is the rank, then `η(y)` is the determinant of `-ad y` on `V`. -/
theorem adjointEta_eq_det_neg_restrict {C : Subalgebra F A} (hcomm : ∀ a b : C, a * b = b * a)
    {V : Submodule F A} (hVC : IsCompl C.toSubmodule V)
    (hdim : finrank F C = lieAlgebraRank F A) {y : A} (hy : y ∈ C)
    (hV : ∀ v ∈ V, adjointEndomorphism F y v ∈ V) :
    adjointEta F y = LinearMap.det (-((adjointEndomorphism F y).restrict hV)) := by
  have hC : ∀ c ∈ C.toSubmodule, adjointEndomorphism F y c ∈ C.toSubmodule := by
    intro c hc
    have h : y * c - c * y = 0 :=
      sub_eq_zero.2 (congrArg Subtype.val (hcomm ⟨y, hy⟩ ⟨c, hc⟩))
    rw [adjointEndomorphism_apply, h]
    exact C.toSubmodule.zero_mem
  have hzero : (adjointEndomorphism F y).restrict hC = 0 := by
    ext c
    have h : y * c - c * y = 0 :=
      sub_eq_zero.2 (congrArg Subtype.val (hcomm ⟨y, hy⟩ ⟨c, c.property⟩))
    simp [h]
  have hsplit := IdempotentCentralizer.charpoly_eq_mul_of_isCompl (adjointEndomorphism F y) hVC hC hV
  rw [hzero, LinearMap.charpoly_zero] at hsplit
  have hdimC : finrank F C.toSubmodule = lieAlgebraRank F A := hdim
  set f := (adjointEndomorphism F y).restrict hV
  have hcoeff : (X ^ lieAlgebraRank F A * f.charpoly).coeff (lieAlgebraRank F A) =
      f.charpoly.coeff 0 := by
    simpa using coeff_X_pow_mul f.charpoly (lieAlgebraRank F A) 0
  rw [adjointEta, hsplit, hdimC, hcoeff, show -f = (-1 : F) • f from (neg_one_smul F f).symm,
    LinearMap.det_smul, LinearMap.det_eq_sign_charpoly_coeff, ← mul_assoc, ← pow_add,
    ← two_mul, pow_mul, neg_one_sq, one_pow, one_mul]

/-- At a regular element `x` whose centralizer `C` is complementary to the image of `ad x`, the
centralizer has the dimension of the rank. -/
theorem finrank_centralizer_eq_lieAlgebraRank {x : A} (hx : x ∈ regularSet F A)
    (hVC : IsCompl (Subalgebra.centralizer F ({x} : Set A)).toSubmodule
      (LinearMap.range (adjointEndomorphism F x))) :
    finrank F (Subalgebra.centralizer F ({x} : Set A)) = lieAlgebraRank F A := by
  set C := Subalgebra.centralizer F ({x} : Set A)
  set V := LinearMap.range (adjointEndomorphism F x)
  have hC : ∀ c ∈ C.toSubmodule, adjointEndomorphism F x c ∈ C.toSubmodule := by
    intro c hc
    have h : x * c - c * x = 0 := by
      have := (Subalgebra.mem_centralizer_iff F).1 hc x (Set.mem_singleton x)
      rw [this, sub_self]
    rw [adjointEndomorphism_apply, h]
    exact C.toSubmodule.zero_mem
  have hV : ∀ v ∈ V, adjointEndomorphism F x v ∈ V := fun v _ => LinearMap.mem_range_self _ v
  have hzero : (adjointEndomorphism F x).restrict hC = 0 := by
    ext c
    have h : x * c - c * x = 0 := by
      have := (Subalgebra.mem_centralizer_iff F).1 c.property x (Set.mem_singleton x)
      rw [this, sub_self]
    simp [h]
  -- `ad x` is injective on `V`
  have hinj : Function.Injective ((adjointEndomorphism F x).restrict hV) := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    have hv' : x * (v : A) - (v : A) * x = 0 := by
      simpa using congrArg Subtype.val hv
    have hvC : (v : A) ∈ C.toSubmodule := by
      rw [Subalgebra.mem_toSubmodule, Subalgebra.mem_centralizer_iff]
      intro z hz
      rw [Set.mem_singleton_iff.1 hz]
      exact sub_eq_zero.1 hv'
    exact Subtype.ext (Submodule.disjoint_def.1 hVC.disjoint _ hvC v.property)
  have hdet : LinearMap.det ((adjointEndomorphism F x).restrict hV) ≠ 0 := by
    have hbij : Function.Bijective ((adjointEndomorphism F x).restrict hV) :=
      ⟨hinj, LinearMap.injective_iff_surjective.1 hinj⟩
    exact (LinearMap.isUnit_iff_isUnit_det _).1
      ((Module.End.isUnit_iff _).2 hbij) |>.ne_zero
  have hsplit := IdempotentCentralizer.charpoly_eq_mul_of_isCompl (adjointEndomorphism F x) hVC hC hV
  rw [hzero, LinearMap.charpoly_zero] at hsplit
  have hq0 : ((adjointEndomorphism F x).restrict hV).charpoly.coeff 0 ≠ 0 := by
    intro h0
    apply hdet
    rw [LinearMap.det_eq_sign_charpoly_coeff, h0, mul_zero]
  have hq : ((adjointEndomorphism F x).restrict hV).charpoly ≠ 0 := fun h => hq0 (by simp [h])
  have htrail := (mem_regularSet_iff F x).1 hx
  rw [hsplit, mul_comm, natTrailingDegree_mul_X_pow hq,
    natTrailingDegree_eq_zero.2 (Or.inr hq0), zero_add] at htrail
  exact htrail

end Eta

end Langlands.HarmonicAnalysis.UnitConjugation
