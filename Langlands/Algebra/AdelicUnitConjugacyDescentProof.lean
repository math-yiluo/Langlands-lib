import Langlands.Algebra.AdelicUnitConjugacyDescent
import Langlands.Algebra.ReducedNormRegular
import Langlands.Global.AdeleUnitSelection
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.LinearAlgebra.FreeModule.StrongRankCondition
import Mathlib.LinearAlgebra.TensorProduct.Finiteness
import Mathlib.RingTheory.Flat.FaithfullyFlat.Algebra

/-! # Conjugacy descent over adeles -/

noncomputable section

set_option autoImplicit false

open NumberField
open Langlands.CentralSimple Langlands.Global
open scoped TensorProduct

namespace Langlands

variable {k : Type} [Field k] [NumberField k]

section Polynomial

variable {S : Type} [CommRing S] [Algebra (Adeles k) S] [Module.FaithfullyFlat (Adeles k) S]

private theorem span_aeval_field_eq_top {ι : Type} (p : MvPolynomial ι (Adeles k)) (t : ι → S)
    (ht : IsUnit (MvPolynomial.aeval t p)) :
    Ideal.span (Set.range fun c : ι → k => MvPolynomial.eval (algebraMap k (Adeles k) ∘ c) p) = ⊤ := by
  let g (c : ι → k) := MvPolynomial.eval (algebraMap k (Adeles k) ∘ c) p
  let I := Ideal.span (Set.range g)
  let J := I.map (algebraMap (Adeles k) S)
  by_contra hI
  have hJ : J ≠ ⊤ := by
    intro h
    apply hI
    change I = ⊤
    rw [← Ideal.comap_map_eq_self_of_faithfullyFlat (B := S) I,
      show I.map (algebraMap (Adeles k) S) = ⊤ from h, Ideal.comap_top]
  obtain ⟨m, hm, hJm⟩ := Ideal.exists_le_maximal J hJ
  let : m.IsMaximal := hm
  let q := Ideal.Quotient.mk m
  let f := q.comp (algebraMap (Adeles k) S)
  let fk := f.comp (algebraMap k (Adeles k))
  have hzero : MvPolynomial.map f p = 0 := by
    apply MvPolynomial.funext_set _ (fun _ => Set.infinite_range_of_injective fk.injective)
    intro z hz
    choose c hc using fun i => hz i (Set.mem_univ i)
    have hc' : f ∘ (algebraMap k (Adeles k) ∘ c) = z := funext hc
    have hmem : algebraMap (Adeles k) S (g c) ∈ m :=
      hJm (Ideal.mem_map_of_mem _ (Ideal.subset_span (Set.mem_range_self c)))
    rw [← hc', MvPolynomial.eval_map, ← MvPolynomial.eval₂_comp, map_zero]
    exact Ideal.Quotient.eq_zero_iff_mem.mpr hmem
  have hu := ht.map q
  change IsUnit (q (MvPolynomial.aeval t p)) at hu
  rw [MvPolynomial.aeval_def, MvPolynomial.hom_eval₂, ← MvPolynomial.eval_map,
    hzero, map_zero] at hu
  exact not_isUnit_zero hu

private theorem exists_isUnit_eval {ι : Type} (p : MvPolynomial ι (Adeles k)) (t : ι → S)
    (ht : IsUnit (MvPolynomial.aeval t p)) :
    ∃ a : ι → (Adeles k), IsUnit (MvPolynomial.eval a p) := by
  classical
  let g (c : ι → k) := MvPolynomial.eval (algebraMap k (Adeles k) ∘ c) p
  have h1 : (1 : Adeles k) ∈ Ideal.span (Set.range g) := by
    rw [span_aeval_field_eq_top p t ht]
    exact Submodule.mem_top
  obtain ⟨c, hc⟩ := Finsupp.mem_ideal_span_range_iff_exists_finsupp.mp h1
  have hc' : ∑ i : c.support, c i * g i = 1 := by
    rw [Finset.sum_coe_sort c.support (fun i => c i * g i)]
    exact hc
  obtain ⟨e, he, hu⟩ := exists_adeleUnitSelection (fun i : c.support => g i) (fun i => c i) hc'
  let a (j : ι) : Adeles k := ∑ i : c.support, e i * algebraMap k (Adeles k) (i.val j)
  have ha : MvPolynomial.eval a p = ∑ i : c.support, e i * g i := by
    apply adeles_eq_of_projections
    intro v
    let f := (adeleProjection k v).toRingHom
    obtain ⟨i, hi⟩ := he v
    have hfe (j : c.support) : f (e j) = if i = j then 1 else 0 := hi j
    have hproj (j : ι) : f (a j) = f (algebraMap k (Adeles k) (i.val j)) := by
      simp only [a, map_sum, map_mul, hfe]
      simp [ite_mul]
    have hh : f ∘ a = f ∘ (algebraMap k (Adeles k) ∘ i.val) := funext hproj
    change f (MvPolynomial.eval a p) = f (∑ i : c.support, e i * g i)
    rw [MvPolynomial.eval₂_comp f a p, hh,
      ← MvPolynomial.eval₂_comp f (algebraMap k (Adeles k) ∘ i.val) p]
    change f (g i) = _
    simp only [map_sum, map_mul, hfe]
    simp [ite_mul]
  exact ⟨a, ha.symm ▸ hu⟩

end Polynomial

section Algebra

variable {A : Type} [Ring A] [Algebra (Adeles k) A] [Module.Free (Adeles k) A] [Module.Finite (Adeles k) A]
  {S : Type} [CommRing S] [Algebra (Adeles k) S] [Module.FaithfullyFlat (Adeles k) S]

/-- An adelic submodule containing a unit after faithfully flat extension already
contains a unit in the original finite free algebra. -/
theorem exists_unit_in_adelic_submodule (U : Submodule (Adeles k) A) (z : S ⊗[Adeles k] U)
    (hz : IsUnit (U.subtype.baseChange S z)) : ∃ x : Aˣ, (x : A) ∈ U := by
  classical
  obtain ⟨m, c, u, hu⟩ := TensorProduct.exists_sum_tmul_eq z
  obtain ⟨v⟩ : Nonempty (NumberField.InfinitePlace k) := inferInstance
  let f : Adeles k →+* v.Completion := (adeleProjection k (.inl v)).toRingHom
  let : Nontrivial (Adeles k) := f.domain_nontrivial
  let B := Module.finBasis (Adeles k) A
  let P := MvPolynomial (Fin m) (Adeles k)
  let y : P ⊗[Adeles k] A := ∑ j : Fin m, MvPolynomial.X j ⊗ₜ[Adeles k] (u j : A)
  let p := Algebra.norm P y
  have heval (T : Type) [CommRing T] [Algebra (Adeles k) T] (t : Fin m → T) :
      MvPolynomial.aeval t p = Algebra.norm T (∑ j : Fin m, t j ⊗ₜ[Adeles k] (u j : A)) := by
    rw [show p = Algebra.norm P y from rfl, ← norm_baseChange_naturality B (MvPolynomial.aeval t) y]
    simp only [y, map_sum, Algebra.TensorProduct.map_tmul, MvPolynomial.aeval_X, AlgHom.id_apply]
  have hval : IsUnit (MvPolynomial.aeval c p) := by
    rw [heval]
    have hz' := congrArg (U.subtype.baseChange S) hu
    simp only [map_sum, LinearMap.baseChange_tmul, Submodule.subtype_apply] at hz'
    rw [← hz']
    exact hz.map (Algebra.norm S)
  obtain ⟨t, ht⟩ := exists_isUnit_eval p c hval
  rw [← MvPolynomial.aeval_eq_eval, heval,
    ← Algebra.norm_eq_of_algEquiv (Algebra.TensorProduct.lid (Adeles k) A)] at ht
  let x : U := ∑ j : Fin m, t j • u j
  have hx : Algebra.TensorProduct.lid (Adeles k) A (∑ j : Fin m, t j ⊗ₜ[Adeles k] (u j : A)) = (x : A) := by
    simp [x]
  rw [hx] at ht
  have hxUnit : IsUnit (x : A) := (Algebra.lmul_isUnit_iff (R := (Adeles k))).mp
    ((LinearMap.isUnit_iff_isUnit_det _).mpr ht)
  exact ⟨hxUnit.unit, hxUnit.unit_spec.symm ▸ x.property⟩

/-- Units conjugate after faithfully flat extension of the adele ring
are conjugate in the original finite free algebra. -/
theorem isConj_of_isConj_adelicExtendUnit {a b : Aˣ}
    (h : IsConj (extendUnit (F := (Adeles k)) S a) (extendUnit (F := (Adeles k)) S b)) : IsConj a b := by
  obtain ⟨w, hw⟩ := isConj_iff.mp h
  let D := LinearMap.mulLeft (Adeles k) (a : A) - LinearMap.mulRight (Adeles k) (b : A)
  let D' := LinearMap.mulLeft S ((1 : S) ⊗ₜ[Adeles k] (a : A)) -
    LinearMap.mulRight S ((1 : S) ⊗ₜ[Adeles k] (b : A))
  have hD : D.baseChange S = D' := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro e z
    simp only [D, D', LinearMap.baseChange_tmul, LinearMap.sub_apply, LinearMap.mulLeft_apply,
      LinearMap.mulRight_apply, Algebra.TensorProduct.tmul_mul_tmul, mul_one, one_mul,
      TensorProduct.tmul_sub]
  have hw' : extendUnit (F := (Adeles k)) S a * w⁻¹ = w⁻¹ * extendUnit (F := (Adeles k)) S b := by
    calc
      _ = w⁻¹ * (w * extendUnit (F := (Adeles k)) S a * w⁻¹) := by group
      _ = _ := by rw [hw]
  have hz : (w⁻¹ : (S ⊗[Adeles k] A)ˣ).val ∈ D'.ker := by
    exact sub_eq_zero.mpr (congrArg Units.val hw')
  rw [← hD] at hz
  change _ ∈ LinearMap.ker (TensorProduct.AlgebraTensorModule.lTensor S S D) at hz
  rw [Module.Flat.ker_lTensor_eq] at hz
  obtain ⟨z, hz⟩ := hz
  change D.ker.subtype.baseChange S z = (w⁻¹ : (S ⊗[Adeles k] A)ˣ).val at hz
  obtain ⟨x, hx⟩ := exists_unit_in_adelic_submodule D.ker z (hz ▸ (w⁻¹).isUnit)
  have hax : a * x = x * b := Units.ext (sub_eq_zero.mp hx)
  exact isConj_iff.mpr ⟨x⁻¹, by rw [inv_inv, mul_assoc, hax, inv_mul_cancel_left]⟩

end Algebra

/-- The faithfully flat descent statement for units of adelic algebras. -/
theorem adelicUnitConjugacyDescent : AdelicUnitConjugacyDescent := by
  intro k _ _ A _ _ _ _ S _ _ _ a b h
  exact isConj_of_isConj_adelicExtendUnit (k := k) h

end Langlands
