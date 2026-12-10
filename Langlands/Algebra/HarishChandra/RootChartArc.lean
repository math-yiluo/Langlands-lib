import Langlands.Algebra.HarishChandra.RootChartCoordinates

/-!
# Formal conjugation from inverse root charts
-/

namespace Langlands.Algebra.HarishChandra.LieRootChart.Data

open RootExponentialChart GenericRootArc RootArcLocalization
open scoped Matrix TensorProduct

noncomputable section

variable {k L ι : Type*} [Field k] [LieRing L] [LieAlgebra k L] [Fintype ι] [DecidableEq ι]
  (C : Data k L ι)

local notation "U" => MvPolynomial ι k

theorem rootColumn_generic (i : ι) (hi : i ∈ C.roots) :
    matrices C.matrix (RingHom.id U) i *ᵥ base C.roots (RingHom.id U) =
      Pi.single i (rootFactor C.matrix C.roots i) := by
  have h := C.rootColumn (A := U) (base C.roots (RingHom.id U))
    (fun j hj => by simp [base, hj]) hi
  change matrices C.matrix (RingHom.id U) i *ᵥ base C.roots (RingHom.id U) = _ at h
  have hi' := congrFun h i
  rw [Pi.single_eq_same] at hi'
  rw [h, rootFactor, hi']

variable {A : Type*} [CommRing A]

theorem map_rootFactor [Algebra k A] (f : U →+* A) (hf : f.comp MvPolynomial.C = algebraMap k A)
    {i : ι} (hi : i ∈ C.roots) :
    f (rootFactor C.matrix C.roots i) = -C.weightValue i (base C.roots f) := by
  have h := C.rootColumn (base C.roots f) (fun j hj => by simp [base, hj]) hi
  have h' := congrFun h i
  rw [Pi.single_eq_same] at h'
  rw [rootFactor, map_rootColumn]
  simpa only [matrices, hf] using h'

theorem rootFactor_ne_zero {i : ι} (hi : i ∈ C.roots) :
    rootFactor C.matrix C.roots i ≠ 0 := by
  intro hz
  apply C.weight_ne_zero i hi
  funext j
  by_cases hj : j ∈ C.roots
  · exact C.weight_zero i j hj
  · let f := MvPolynomial.eval₂Hom (RingHom.id k) (Pi.single j (1 : k))
    have hf : f.comp MvPolynomial.C = algebraMap k k := by
      ext a
      simp [f]
    have h := C.map_rootFactor f hf hi
    rw [hz, map_zero] at h
    have hb : base C.roots f = Pi.single j (1 : k) := by
      funext l
      by_cases hl : l ∈ C.roots
      · have hlj : l ≠ j := fun he => hj (he ▸ hl)
        simp [base, hl, Pi.single_eq_of_ne hlj]
      · simp [base, hl, f]
    rw [hb] at h
    simpa [weightValue, RankOneSlice.linearForm_apply, Pi.single_apply, mul_ite] using h.symm

theorem prime_rootFactor {i : ι} (hi : i ∈ C.roots) : Prime (rootFactor C.matrix C.roots i) :=
  RootArcLocalization.prime_rootFactor C.matrix C.roots i (C.rootFactor_ne_zero hi)

theorem existsUnique_chart [Algebra ℚ A] (f : U →+* A) (active : List ι)
    (hn : active.Nodup) (hs : ∀ i ∈ active, i ∈ C.roots)
    (hunit : IsUnit (f (denominator C.matrix C.roots active))) :
    ∃! z, Solves (matrices C.matrix f) C.exponent active (base C.roots f) (arc C.roots f) z := by
  apply existsUnique_of_isUnit C.matrix C.roots f C.exponent active hn _ hunit
  intro i hi j
  rw [C.rootColumn_generic i (hs i hi), Pi.single_apply]

section Conjugation

variable [Algebra k A] [Algebra ℚ A]

/-- The product of root exponentials attached to a chart solution. -/
def chartEquiv (z : ι → PowerSeries A) (active : List ι) :
    (PowerSeries A ⊗[k] L) ≃ₗ⁅PowerSeries A⁆ (PowerSeries A ⊗[k] L) :=
  innerProduct C.basis C.direction C.exponent C.matrix_pow z active

theorem chartEquiv_apply (f : U →+* A) (hf : f.comp MvPolynomial.C = algebraMap k A)
    (active : List ι) {x z : ι → PowerSeries A} {h : ι → A}
    (hz : Solves (matrices C.matrix f) C.exponent active h x z) :
    C.chartEquiv z active (C.vector (slice active (PowerSeries.C ∘ h) z)) = C.vector x := by
  apply (C.basis.baseChange (PowerSeries A)).equivFun.injective
  change ((C.basis.baseChange (PowerSeries A)).repr
    (C.chartEquiv z active (C.vector (slice active (PowerSeries.C ∘ h) z))) : ι → PowerSeries A) =
    ((C.basis.baseChange (PowerSeries A)).repr (C.vector x) : ι → PowerSeries A)
  rw [chartEquiv, innerProduct_repr, C.repr_vector, C.repr_vector]
  have he : (fun i => (C.matrix i).map (algebraMap k (PowerSeries A))) =
      fun i => (matrices C.matrix f i).map PowerSeries.C := by
    funext i
    ext j l
    simp [matrices, hf, PowerSeries.algebraMap_apply]
  change product (fun i => (C.matrix i).map (algebraMap k (PowerSeries A))) C.exponent
    z active (slice active (PowerSeries.C ∘ h) z) = x
  rw [he]
  exact hz.2

theorem chartEquiv_constantCoeff (z : ι → PowerSeries A) (active : List ι)
    (hz : ∀ i ∈ active, PowerSeries.constantCoeff (z i) = 0)
    (y : PowerSeries A ⊗[k] L) (j : ι) :
    PowerSeries.constantCoeff ((C.basis.baseChange (PowerSeries A)).repr
        (C.chartEquiv z active y) j) =
      PowerSeries.constantCoeff ((C.basis.baseChange (PowerSeries A)).repr y j) :=
  innerProduct_constantCoeff C.basis C.direction C.exponent C.matrix_pow z active hz y j

theorem chartEquiv_projection {V : Type*} [AddCommGroup V] [Module k V]
    (τ : L →ₗ[k] V) (hτ : ∀ x y : L, τ ⁅x, y⁆ = 0)
    (z : ι → PowerSeries A) (active : List ι) (y : PowerSeries A ⊗[k] L) :
    τ.baseChange (PowerSeries A) (C.chartEquiv z active y) = τ.baseChange (PowerSeries A) y :=
  innerProduct_preserves C.basis C.direction C.exponent C.matrix_pow z active _
    (baseChange_projection_lie τ hτ) y

end Conjugation
end
end Langlands.Algebra.HarishChandra.LieRootChart.Data
