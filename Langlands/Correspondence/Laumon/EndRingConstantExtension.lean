import Langlands.Correspondence.Laumon.EndConstantExtensionMaps

/-!
# The end ring under a finite extension of the constants

For finite fields `k ⊆ k₁`, the end ring `endRing k₁` (power series over `k₁` separable over
`k₁(t)`) is the base change `endRing k ⊗_k k₁` through `endRingMap k k₁` and the constants.
-/

noncomputable section

universe u

open Polynomial CategoryTheory AlgebraicGeometry

namespace Langlands.Henniart.Laumon

section Descent

variable (k k₁ : Type u) [Field k] [Field k₁] [Algebra k k₁]

theorem laurentSeriesMap_C (c : k) :
    laurentSeriesMap k k₁ (HahnSeries.C c) = HahnSeries.C (algebraMap k k₁ c) := by
  ext n
  simp only [laurentSeriesMap_coeff, HahnSeries.C_apply, HahnSeries.coeff_single]
  split_ifs <;> simp

theorem algebraMap_ratFunc_C (c : k) :
    algebraMap (RatFunc k) (LaurentSeries k) (algebraMap k[X] (RatFunc k) (Polynomial.C c)) =
      HahnSeries.C c := by
  rw [RatFunc.algebraMap_C, ← RatFunc.algebraMap_eq_C, algebraMap_ratFunc_algebraMap,
    HahnSeries.ofPowerSeries_C]

/-- **Descent of separability.** A Laurent series over `k` whose coefficientwise image over
`k₁` is separable over `k₁(t)` is separable over `k(t)`. -/
theorem mem_endField_of_laurentSeriesMap_mem [Algebra.IsSeparable k k₁] (p : LaurentSeries k)
    (hp : laurentSeriesMap k k₁ p ∈ endField k₁) : p ∈ endField k := by
  let _ : Algebra (RatFunc k) (LaurentSeries k₁) :=
    ((laurentSeriesMap k k₁).comp (algebraMap (RatFunc k) (LaurentSeries k))).toAlgebra
  set E := separableClosure (RatFunc k) (LaurentSeries k₁) with hE
  have hconst : ∀ a : k, algebraMap (RatFunc k) (LaurentSeries k₁) (algebraMap k (RatFunc k) a) =
      HahnSeries.C (algebraMap k k₁ a) := by
    intro a
    change laurentSeriesMap k k₁ (algebraMap (RatFunc k) (LaurentSeries k)
      (algebraMap k (RatFunc k) a)) = _
    rw [algebraMap_ratFunc_algebraMap, HahnSeries.ofPowerSeries_C, laurentSeriesMap_C]
  have hC : ∀ c : k₁, (HahnSeries.C c : LaurentSeries k₁) ∈ E := by
    intro c
    rw [hE, mem_separableClosure_iff]
    refine (Polynomial.Separable.map (f := algebraMap k (RatFunc k))
      (Algebra.IsSeparable.isSeparable k c)).of_dvd (minpoly.dvd _ _ ?_)
    have h : (algebraMap (RatFunc k) (LaurentSeries k₁)).comp (algebraMap k (RatFunc k)) =
        (HahnSeries.C : k₁ →+* LaurentSeries k₁).comp (algebraMap k k₁) :=
      RingHom.ext hconst
    rw [aeval_def, eval₂_map, h, ← hom_eval₂, ← aeval_def, minpoly.aeval, map_zero]
  have hX : algebraMap (RatFunc k₁) (LaurentSeries k₁) (algebraMap k₁[X] (RatFunc k₁) X) ∈ E := by
    have h : algebraMap (RatFunc k₁) (LaurentSeries k₁) (algebraMap k₁[X] (RatFunc k₁) X) =
        algebraMap (RatFunc k) (LaurentSeries k₁) (algebraMap k[X] (RatFunc k) X) := by
      change _ = laurentSeriesMap k k₁ (algebraMap (RatFunc k) (LaurentSeries k)
        (algebraMap k[X] (RatFunc k) X))
      rw [← RingHom.comp_apply (laurentSeriesMap k k₁), laurentSeriesMap_comp_algebraMap,
        RingHom.comp_apply, ratFuncMap_algebraMap, Polynomial.map_X]
    rw [h]
    exact E.algebraMap_mem _
  have hpoly : ∀ a : k₁[X],
      algebraMap (RatFunc k₁) (LaurentSeries k₁) (algebraMap k₁[X] (RatFunc k₁) a) ∈ E := by
    intro a
    induction a using Polynomial.induction_on' with
    | add p q hp hq => rw [map_add, map_add]; exact E.add_mem hp hq
    | monomial n c =>
      rw [← C_mul_X_pow_eq_monomial, map_mul, map_mul, map_pow, map_pow,
        algebraMap_ratFunc_C]
      exact E.mul_mem (hC c) (E.pow_mem hX n)
  have hA : ∀ r : RatFunc k₁, algebraMap (RatFunc k₁) (LaurentSeries k₁) r ∈ E := by
    intro r
    obtain ⟨a, b, -, rfl⟩ := IsFractionRing.div_surjective (A := k₁[X]) r
    rw [map_div₀]
    exact E.div_mem (hpoly a) (hpoly b)
  let φ : RatFunc k₁ →+* E := (algebraMap (RatFunc k₁) (LaurentSeries k₁)).codRestrict E hA
  have hq : IsSeparable (RatFunc k₁) (laurentSeriesMap k k₁ p) := mem_separableClosure_iff.mp hp
  have hB : IsSeparable E (laurentSeriesMap k k₁ p) := by
    refine (Polynomial.Separable.map (f := φ) hq).of_dvd (minpoly.dvd _ _ ?_)
    have h : (algebraMap E (LaurentSeries k₁)).comp φ =
        algebraMap (RatFunc k₁) (LaurentSeries k₁) := RingHom.ext fun _ => rfl
    rw [aeval_def, eval₂_map, h, ← aeval_def, minpoly.aeval]
  have hS : IsSeparable (RatFunc k) (laurentSeriesMap k k₁ p) :=
    IsSeparable.of_algebra_isSeparable_of_isSeparable (RatFunc k) hB
  let f : LaurentSeries k →ₐ[RatFunc k] LaurentSeries k₁ :=
    { laurentSeriesMap k k₁ with commutes' := fun _ => rfl }
  exact mem_separableClosure_iff.mpr (IsSeparable.of_algHom _ f hS)

end Descent

section Trace

variable (k k₁ : Type u) [Field k] [Field k₁] [Algebra k k₁] [Finite k] [Finite k₁]


omit [Finite k] in
/-- The coefficientwise trace of a Laurent series is the sum of its Galois conjugates. -/
theorem laurentSeriesMap_map_trace (z : LaurentSeries k₁) :
    laurentSeriesMap k k₁ (z.map (Algebra.trace k k₁)) =
      ∑ σ : Gal(k₁/k), @laurentSeriesMap k₁ k₁ _ _ (σ : k₁ →+* k₁).toAlgebra z := by
  ext n
  rw [HahnSeries.coeff_sum, laurentSeriesMap_coeff, HahnSeries.map_coeff,
    trace_eq_sum_automorphisms]
  rfl

/-- The coefficientwise trace preserves separability over the rational functions. -/
theorem map_trace_mem_endField (z : LaurentSeries k₁) (hz : z ∈ endField k₁) :
    z.map (Algebra.trace k k₁) ∈ endField k := by
  refine mem_endField_of_laurentSeriesMap_mem k k₁ _ ?_
  rw [laurentSeriesMap_map_trace]
  exact (endField k₁).sum_mem fun σ _ =>
    @laurentSeriesMap_mem_endField k₁ k₁ _ _ (σ : k₁ →+* k₁).toAlgebra ⟨z, hz⟩

end Trace

section EndRing

variable (k : Type u) [Field k]

/-- The inclusion of the end ring into the Laurent series. -/
def endRingLaurent : endRing k →+* LaurentSeries k :=
  (endField k).val.toRingHom.comp (endRing k).subtype

theorem endRingLaurent_apply (x : endRing k) :
    endRingLaurent k x = ((x : endField k) : LaurentSeries k) :=
  rfl

theorem endRingLaurent_injective : Function.Injective (endRingLaurent k) :=
  fun _ _ h => Subtype.ext (Subtype.ext h)

theorem endRingLaurent_endConstantHom (c : k) :
    endRingLaurent k (endConstantHom k c) = HahnSeries.C c := by
  rw [← HahnSeries.ofPowerSeries_C, ← algebraMap_ratFunc_algebraMap]
  rfl

variable (k₁ : Type u) [Field k₁] [Algebra k k₁]

theorem endRingLaurent_endRingMap (x : endRing k) :
    endRingLaurent k₁ (endRingMap k k₁ x) = laurentSeriesMap k k₁ (endRingLaurent k x) :=
  rfl

theorem laurentSeriesMap_C_mul_coeff (c : k₁) (y : LaurentSeries k) (n : ℤ) :
    (HahnSeries.C c * laurentSeriesMap k k₁ y).coeff n = c * algebraMap k k₁ (y.coeff n) := by
  rw [HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul, laurentSeriesMap_coeff, smul_eq_mul]

/-- The decomposition of a Laurent series over `k₁` along a basis of `k₁` over `k`. -/
theorem eq_sum_C_mul_laurentSeriesMap_of_basis {ι : Type*} [Fintype ι]
    (b : Module.Basis ι k k₁) (y : LaurentSeries k₁) :
    y = ∑ i, HahnSeries.C (b i) * laurentSeriesMap k k₁ (y.map (b.coord i)) := by
  ext n
  rw [HahnSeries.coeff_sum]
  simp only [laurentSeriesMap_C_mul_coeff, HahnSeries.map_coeff]
  conv_lhs => rw [← b.sum_repr (y.coeff n)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Algebra.smul_def, mul_comm, Module.Basis.coord_apply]

end EndRing

section Basis

variable (k k₁ : Type u) [Field k] [Field k₁] [Algebra k k₁] [Finite k] [Finite k₁]

set_option synthInstance.maxHeartbeats 200000

/-- The basis of `k₁` over `k` dual, for the trace form, to `Module.finBasis k k₁`. -/
def traceDualBasis : Module.Basis (Fin (Module.finrank k k₁)) k k₁ :=
  (Algebra.traceForm k k₁).dualBasis (traceForm_nondegenerate k k₁) (Module.finBasis k k₁)

theorem traceDualBasis_coord (j : Fin (Module.finrank k k₁)) (x : k₁) :
    (traceDualBasis k k₁).coord j x = Algebra.trace k k₁ (x * Module.finBasis k k₁ j) := by
  rw [Module.Basis.coord_apply, traceDualBasis, LinearMap.BilinForm.dualBasis_repr_apply,
    Algebra.traceForm_apply]

/-- The coordinates along `traceDualBasis` are coefficientwise traces. -/
theorem map_traceDualBasis_coord (z : LaurentSeries k₁) (j : Fin (Module.finrank k k₁)) :
    z.map ((traceDualBasis k k₁).coord j) =
      (HahnSeries.C (Module.finBasis k k₁ j) * z).map (Algebra.trace k k₁) := by
  ext n
  rw [HahnSeries.map_coeff, HahnSeries.map_coeff, HahnSeries.C_mul_eq_smul, HahnSeries.coeff_smul,
    smul_eq_mul, traceDualBasis_coord, mul_comm]

/-- The coordinates of an element of `endRing k₁` along `traceDualBasis` lie in `endRing k`. -/
theorem exists_endRingLaurent_eq_map_coord (y : endRing k₁) (j : Fin (Module.finrank k k₁)) :
    ∃ x : endRing k,
      endRingLaurent k x = (endRingLaurent k₁ y).map ((traceDualBasis k k₁).coord j) := by
  obtain ⟨P, hP⟩ := (mem_endRing_iff k₁ _).mp y.2
  have hF : (endRingLaurent k₁ y).map ((traceDualBasis k k₁).coord j) ∈ endField k := by
    rw [map_traceDualBasis_coord]
    refine map_trace_mem_endField k k₁ _ ?_
    rw [← endRingLaurent_endConstantHom, ← map_mul]
    exact ((endConstantHom k₁ (Module.finBasis k k₁ j) * y : endRing k₁) : endField k₁).2
  refine ⟨⟨⟨_, hF⟩, (mem_endRing_iff k _).mpr
    ⟨PowerSeries.mk fun n => (traceDualBasis k k₁).coord j (PowerSeries.coeff n P), ?_⟩⟩, rfl⟩
  ext n
  rw [HahnSeries.map_coeff, endRingLaurent_apply, ← hP, PowerSeries.coeff_coe,
    PowerSeries.coeff_coe]
  split_ifs
  · exact (map_zero _).symm
  · rw [PowerSeries.coeff_mk]

/-- The coordinates of the end ring over `k₁` over the end ring over `k`. -/
def endRingCoord (j : Fin (Module.finrank k k₁)) (y : endRing k₁) : endRing k :=
  (exists_endRingLaurent_eq_map_coord k k₁ y j).choose

theorem endRingLaurent_endRingCoord (j : Fin (Module.finrank k k₁)) (y : endRing k₁) :
    endRingLaurent k (endRingCoord k k₁ j y) =
      (endRingLaurent k₁ y).map ((traceDualBasis k k₁).coord j) :=
  (exists_endRingLaurent_eq_map_coord k k₁ y j).choose_spec

theorem eq_sum_endRingMap_mul (y : endRing k₁) :
    y = ∑ j, endRingMap k k₁ (endRingCoord k k₁ j y) *
      endConstantHom k₁ (traceDualBasis k k₁ j) := by
  apply endRingLaurent_injective
  rw [map_sum (endRingLaurent k₁)]
  conv_lhs => rw [eq_sum_C_mul_laurentSeriesMap_of_basis k k₁ (traceDualBasis k k₁)
    (endRingLaurent k₁ y)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [map_mul, endRingLaurent_endRingMap, endRingLaurent_endRingCoord,
    endRingLaurent_endConstantHom, mul_comm]

theorem eq_zero_of_sum_endRingMap_mul_eq_zero (g : Fin (Module.finrank k k₁) → endRing k)
    (h : ∑ j, endRingMap k k₁ (g j) * endConstantHom k₁ (traceDualBasis k k₁ j) = 0)
    (j : Fin (Module.finrank k k₁)) : g j = 0 := by
  apply endRingLaurent_injective
  rw [map_zero]
  ext n
  have h' := congrArg (fun y => (endRingLaurent k₁ y).coeff n) h
  simp only [map_sum (endRingLaurent k₁), map_mul, endRingLaurent_endRingMap,
    endRingLaurent_endConstantHom, HahnSeries.coeff_sum, map_zero, HahnSeries.coeff_zero] at h'
  simp only [mul_comm _ (HahnSeries.C _), laurentSeriesMap_C_mul_coeff] at h'
  have hl := Fintype.linearIndependent_iff.mp (traceDualBasis k k₁).linearIndependent
    (fun j => (endRingLaurent k (g j)).coeff n) (by simpa [Algebra.smul_def, mul_comm] using h')
  simpa using hl j

end Basis

section Pushout

variable (k k₁ : Type u) [Field k] [Field k₁] [Algebra k k₁]

set_option synthInstance.maxHeartbeats 200000

/-- `endRing k` as a `k`-algebra through the constants. -/
@[instance_reducible]
def endRingConstantAlgebra : Algebra k (endRing k) :=
  (endConstantHom k).toAlgebra

/-- `endRing k₁` as an `endRing k`-algebra through `endRingMap`. -/
@[instance_reducible]
def endRingMapAlgebra : Algebra (endRing k) (endRing k₁) :=
  (endRingMap k k₁).toAlgebra

/-- `endRing k₁` as a `k`-algebra through the constants of `k₁`. -/
@[instance_reducible]
def endRingExtendedConstantAlgebra : Algebra k (endRing k₁) :=
  ((endConstantHom k₁).comp (algebraMap k k₁)).toAlgebra

attribute [local instance] endRingConstantAlgebra endRingMapAlgebra endRingExtendedConstantAlgebra

theorem endRing_isScalarTower_constants : IsScalarTower k k₁ (endRing k₁) :=
  IsScalarTower.of_algebraMap_eq fun _ => rfl

theorem endRing_isScalarTower_endRingMap : IsScalarTower k (endRing k) (endRing k₁) :=
  IsScalarTower.of_algebraMap_eq fun c => (endRingMap_endConstantHom k k₁ c).symm

attribute [local instance] endRing_isScalarTower_constants endRing_isScalarTower_endRingMap

/-- **The end ring over `k₁` is the base change of the end ring over `k`.** -/
theorem endRing_isPushout [Finite k] [Finite k₁] :
    Algebra.IsPushout k (endRing k) k₁ (endRing k₁) := by
  let d := traceDualBasis k k₁
  have hli : LinearIndependent (endRing k) (fun j => endConstantHom k₁ (d j)) := by
    rw [Fintype.linearIndependent_iff]
    intro g hg j
    exact eq_zero_of_sum_endRingMap_mul_eq_zero k k₁ g hg j
  have hsp : ⊤ ≤ Submodule.span (endRing k) (Set.range fun j => endConstantHom k₁ (d j)) := by
    intro y _
    rw [eq_sum_endRingMap_mul k k₁ y]
    exact Submodule.sum_mem _ fun j _ => Submodule.smul_mem _ (endRingCoord k k₁ j y)
      (Submodule.subset_span ⟨j, rfl⟩)
  let B := Module.Basis.mk hli hsp
  have heq : (IsScalarTower.toAlgHom k k₁ (endRing k₁)).toLinearMap =
      (Fintype.linearCombination k B).comp d.equivFun.toLinearMap := by
    refine LinearMap.ext fun x => ?_
    simp only [LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe,
      Fintype.linearCombination_apply, Module.Basis.equivFun_apply,
      AlgHom.toLinearMap_apply, IsScalarTower.coe_toAlgHom']
    change endConstantHom k₁ x = _
    conv_lhs => rw [← d.sum_repr x]
    rw [map_sum (endConstantHom k₁)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Algebra.smul_def, Algebra.smul_def, map_mul, Module.Basis.mk_apply]
    rfl
  refine ⟨?_⟩
  rw [heq]
  exact IsBaseChange.comp_equiv d.equivFun (Fintype.linearCombination k B)
    (IsBaseChange.of_fintype_basis k B)

/-- The square of rings `k → endRing k`, `k → k₁`, `endRing k → endRing k₁`, `k₁ → endRing k₁`
is a pushout. -/
theorem endRing_isPushout_commRingCat [Finite k] [Finite k₁] :
    IsPushout (CommRingCat.ofHom (endConstantHom k)) (CommRingCat.ofHom (algebraMap k k₁))
      (CommRingCat.ofHom (endRingMap k k₁)) (CommRingCat.ofHom (endConstantHom k₁)) := by
  have := endRing_isPushout k k₁
  exact CommRingCat.isPushout_of_isPushout k (endRing k) k₁ (endRing k₁)

end Pushout

/-- **The end trait over `k₁` is the base change of the end trait over `k`.** -/
theorem endTrait_isPullback (k k₁ : Type u) [Field k] [Field k₁] [Algebra k k₁] [Finite k]
    [Finite k₁] :
    IsPullback (Spec.map (CommRingCat.ofHom (endRingMap k k₁)))
      (Spec.map (CommRingCat.ofHom (endConstantHom k₁)))
      (Spec.map (CommRingCat.ofHom (endConstantHom k)))
      (Spec.map (CommRingCat.ofHom (algebraMap k k₁))) :=
  isPullback_SpecMap_of_isPushout _ _ _ _ (endRing_isPushout_commRingCat k k₁)

end Langlands.Henniart.Laumon
