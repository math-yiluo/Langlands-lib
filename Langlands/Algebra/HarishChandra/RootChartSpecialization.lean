import Langlands.Algebra.HarishChandra.PowerSeriesSpecialization
import Langlands.Algebra.HarishChandra.RootChartPolynomial

/-!
# Specializing the generic Cartan chart identity
-/

namespace Langlands.Algebra.HarishChandra.LieRootChart.Data

open RootExponentialChart GenericRootArc RootArcLocalization PowerSeriesSpecialization
open IsLocalization
open scoped TensorProduct

noncomputable section

variable {k L ι : Type*} [Field k] [CharZero k] [LieRing L] [LieAlgebra k L]
  [Fintype ι] [DecidableEq ι] (C : Data k L ι)

local notation "U" => MvPolynomial ι k

variable {A : Type*} [CommRing A] [Algebra k A] [Algebra ℚ A]
  {S : Type*} [CommRing S] [Algebra (MvPolynomial ι k) S] [Algebra ℚ S]
  [Away (denominator C.matrix C.roots C.roots) S]

omit [CharZero k] [Algebra ℚ A] [Algebra ℚ S] in
private theorem exists_chartSpecialization (y : ι → PowerSeries A)
    (hy : ∀ i ∈ C.roots, PowerSeries.constantCoeff (y i) = 0)
    (hu : ∀ i ∈ C.roots, IsUnit (C.weightValue i (PowerSeries.constantCoeff ∘ y))) :
    ∃ g : S →+* PowerSeries A,
      (g.comp (algebraMap U S)).comp MvPolynomial.C = algebraMap k (PowerSeries A) ∧
      specialize g ∘ arc C.roots (algebraMap U S) = y := by
  have hd i (hi : i ∈ C.roots) := PowerSeries.X_dvd_iff.mpr (hy i hi)
  let a (i : ι) : PowerSeries A := if hi : i ∈ C.roots then (hd i hi).choose else y i
  have ha (i : ι) : PowerSeries.X ^ transverseWeight C.roots i * a i = y i := by
    by_cases hi : i ∈ C.roots
    · simpa only [a, dite_eq_left hi, transverseWeight, ite_eq_left hi, pow_one]
        using (hd i hi).choose_spec.symm
    · simp [a, hi, transverseWeight]
  let f : U →+* PowerSeries A := MvPolynomial.eval₂Hom (algebraMap k _) a
  have hf : (PowerSeries.constantCoeff.comp f).comp MvPolynomial.C = algebraMap k A := by
    apply RingHom.ext
    intro c
    change PowerSeries.constantCoeff (MvPolynomial.eval₂Hom _ a (MvPolynomial.C c)) = _
    rw [MvPolynomial.eval₂Hom_C, PowerSeries.algebraMap_apply, PowerSeries.constantCoeff_C]
  have hb : base C.roots (PowerSeries.constantCoeff.comp f) = PowerSeries.constantCoeff ∘ y := by
    funext i
    by_cases hi : i ∈ C.roots
    · simp [base, hi, hy i hi]
    · simp [base, hi, f, a]
  have hunit : IsUnit (f (denominator C.matrix C.roots C.roots)) := by
    rw [denominator, map_prod]
    apply IsUnit.prod_iff.mpr
    intro i hi
    have hir := List.mem_toFinset.mp hi
    rw [PowerSeries.isUnit_iff_constantCoeff]
    change IsUnit ((PowerSeries.constantCoeff.comp f) (rootFactor C.matrix C.roots i))
    rw [C.map_rootFactor _ hf hir, hb]
    exact (hu i hir).neg
  let g : S →+* PowerSeries A := Away.lift (S := S) (g := f)
    (denominator C.matrix C.roots C.roots) hunit
  have hg : g.comp (algebraMap U S) = f :=
    Away.lift_comp (S := S) (g := f) (denominator C.matrix C.roots C.roots) hunit
  refine ⟨g, ?_, ?_⟩
  · rw [hg]
    apply RingHom.ext
    intro c
    exact MvPolynomial.eval₂Hom_C _ _ _
  · funext i
    change specialize g (arc C.roots (algebraMap U S) i) = y i
    rw [arc, map_mul, map_pow, specialize_X, specialize_C]
    change _ * (g.comp (algebraMap U S)) (MvPolynomial.X i) = y i
    rw [hg, show f (MvPolynomial.X i) = a i from MvPolynomial.eval₂Hom_X' _ _ _]
    exact ha i

/-- The generic identity evaluates on every arc with a regular Cartan
constant coefficient. Its Cartan arc comes from the same formal chart. -/
theorem exists_cartanArc_of_polynomial
    (q Q : U) {z : ι → PowerSeries S}
    (hz : Solves (matrices C.matrix (algebraMap U S)) C.exponent C.roots
      (base C.roots (algebraMap U S)) (arc C.roots (algebraMap U S)) z)
    (hQ : Q.eval₂ (PowerSeries.C.comp ((algebraMap U S).comp MvPolynomial.C))
        (arc C.roots (algebraMap U S)) =
      sliceValue C.roots (algebraMap U S) q C.roots z)
    (y : ι → PowerSeries A)
    (hy : ∀ i ∈ C.roots, PowerSeries.constantCoeff (y i) = 0)
    (hu : ∀ i ∈ C.roots, IsUnit (C.weightValue i (PowerSeries.constantCoeff ∘ y))) :
    ∃ (w v : ι → PowerSeries A),
      (∀ i ∈ C.roots, w i = 0) ∧ (∀ i, PowerSeries.constantCoeff (v i) = 0) ∧
      C.chartEquiv v C.roots (C.vector w) = C.vector y ∧
      Q.eval₂ (algebraMap k (PowerSeries A)) y = q.eval₂ (algebraMap k (PowerSeries A)) w := by
  obtain ⟨g, hg, hy'⟩ := C.exists_chartSpecialization (S := S) y hy hu
  let ψ := specialize g
  let f := algebraMap U S
  let w := ψ ∘ slice C.roots (PowerSeries.C ∘ base C.roots f) z
  let v := ψ ∘ z
  have hv (i : ι) : PowerSeries.constantCoeff (v i) = 0 := by
    simp [v, ψ, hz.1 i]
  have hw (i : ι) (hi : i ∈ C.roots) : w i = 0 := by
    simp [w, slice, base, hi]
  have hcoeff : ψ.comp (PowerSeries.C.comp (f.comp MvPolynomial.C)) =
      algebraMap k (PowerSeries A) := by
    apply RingHom.ext
    intro c
    change specialize g (PowerSeries.C (f (MvPolynomial.C c))) = _
    rw [specialize_C]
    exact DFunLike.congr_fun hg c
  have hm (i : ι) : ((matrices C.matrix f i).map PowerSeries.C).map ψ =
      (C.matrix i).map (algebraMap k (PowerSeries A)) := by
    apply Matrix.ext
    intro j l
    exact DFunLike.congr_fun hcoeff (C.matrix i j l)
  refine ⟨w, v, hw, hv, ?_, ?_⟩
  · apply (C.basis.baseChange (PowerSeries A)).equivFun.injective
    change ((C.basis.baseChange (PowerSeries A)).repr
      (C.chartEquiv v C.roots (C.vector w)) : ι → PowerSeries A) =
      ((C.basis.baseChange (PowerSeries A)).repr (C.vector y) : ι → PowerSeries A)
    rw [chartEquiv, innerProduct_repr, C.repr_vector, C.repr_vector]
    have hprod := congrArg (fun a => ψ ∘ a) hz.2
    rw [map_product, funext hm] at hprod
    exact hprod.trans hy'
  · have he := congrArg ψ hQ
    unfold sliceValue at he
    rw [MvPolynomial.hom_eval₂, MvPolynomial.hom_eval₂, hcoeff] at he
    change Q.eval₂ _ (ψ ∘ arc C.roots f) = q.eval₂ _ w at he
    rwa [hy'] at he

end
end Langlands.Algebra.HarishChandra.LieRootChart.Data
