import Langlands.Covering.KazhdanPatterson.KPLocalSphericalVectors
import Langlands.Covering.KazhdanPatterson.KPAdelicTorusLocalTopology
import Langlands.Group.GL.UpperUnipotentUnitPowers

/-!
# The local Jacquet integral at one place of the Kazhdan–Patterson cover

For a place `v` of a number field `K`, this module defines the local Jacquet integral
`J_v(φ)(u) = ∫ φ(u w̃₀⁻¹ ñ_v(Y)) ψ_v(-∑ᵢ Y_{i,i+1}) dY`
on the local cover `G̃_v` of `GL_r(K_v)` given by the local cocycle of
`RestrictedProductCocycleData`, the local factor at `v` of the adelic Jacquet integral
`kpPlaceSetWhittakerIntegral`. Here `Y` runs over the coordinates of the upper unitriangular group
`N(K_v)` (the positions `i < j`), `ñ_v` is the canonical splitting `kpLocalUpperUnipotentLift` of
`N(K_v)`, `w̃₀` is the element `(1, P_{w₀})` of the cocycle coordinates above the permutation matrix
of the longest permutation `w₀ = Fin.revPerm`, and `dY` is the product of copies of a Haar measure
`μ_v` on `K_v`. The value `⟨λ_{η_v}, v_{0,v}⟩` of the local Whittaker functional of Kazhdan and
Patterson (*Metaplectic forms*, p. 119, and *Corrections*, p. 419) on the normalized spherical
vector is this integral, for `φ` the spherical vector and `u = η_v`, with the measure normalized by
`μ_v(𝒪_v) = 1`.

It contains

* `strictUpper_weylInversionMatrix` and `weylInversionUnipotent`: the matrix `1 + Y`, with `Y` placed
  at the inversion positions of a permutation, as an upper unitriangular matrix;
* `kpLocalJacquetIntegral`: the local Jacquet integral;
* `IsKPPlaceHaar`: a Haar measure on `K_v` for which `𝒪_v` has measure one;
* `isCompact_kpNumberFieldIntegralRings_inl` and `exists_isKPPlaceHaar`: at a finite place the ring
  `𝒪_v` is compact, so such a measure exists.

At an infinite place `𝒪_v` is the whole completion in `kpNumberFieldIntegralRings`, and no Haar
measure gives it measure one.
-/

set_option autoImplicit false

noncomputable section

namespace Langlands.KazhdanPatterson

open MeasureTheory Langlands.Global Langlands.GeneralLinear Langlands.Covering.GenuineAutomorphic
open IsDedekindDomain KTheory NumberField GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (sectionMap)

attribute [local instance] trivialCoefficientAction

universe u w

section Matrix

variable {r : ℕ} {R : Type*} [CommRing R]

/-- The matrix `weylInversionMatrix w Y` is strictly upper triangular: the inversion positions
`(i, j)` of `w⁻¹` satisfy `i < j`. -/
theorem strictUpper_weylInversionMatrix (w : Equiv.Perm (Fin r))
    (Y : permutationInversions r w⁻¹ → R) :
    UpperUnipotentFactorization.StrictUpper (weylInversionMatrix w Y) := by
  intro i j hij
  simp only [weylInversionMatrix, Matrix.of_apply]
  rw [dite_eq_right_iff]
  intro h
  exact absurd (Finset.mem_filter.mp h).2.1 hij

/-- The upper unitriangular matrix `1 + weylInversionMatrix w Y`, the element of `N_w(R)` with
coordinates `Y`. -/
def weylInversionUnipotent (w : Equiv.Perm (Fin r)) (Y : permutationInversions r w⁻¹ → R) :
    upperUnipotent r R :=
  upperUnipotentOfStrict (weylInversionMatrix w Y) (strictUpper_weylInversionMatrix w Y)

@[simp]
theorem weylInversionUnipotent_val (w : Equiv.Perm (Fin r))
    (Y : permutationInversions r w⁻¹ → R) :
    (weylInversionUnipotent w Y).val.val = 1 + weylInversionMatrix w Y :=
  rfl

end Matrix

section Local

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ} {A : Type w}
  [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  (hA : ∀ a : A, a ^ n = 1)

local notation "F" => KTheory.placeCompletion K

/-- The local Jacquet integral `J_v(φ)(u) = ∫ φ(u w̃₀⁻¹ ñ_v(Y)) ψ_v(-∑ᵢ Y_{i,i+1}) dY` at the place
`v`: `Y` runs over the coordinates `permutationInversions r w₀⁻¹` of the upper unitriangular group
`N(K_v)`, `w₀ = Fin.revPerm`, with the product of copies of the measure `μv`; `ñ_v(Y)` is the
canonical lift `kpLocalUpperUnipotentLift` of `1 + Y`, and `w̃₀ = sectionMap (P_{w₀})` the element
with coordinates `(1, P_{w₀})`. It is Bochner's integral: the value where the integrand is
integrable and `0` otherwise. -/
def kpLocalJacquetIntegral (v : NumberFieldPlace K) (μv : @Measure (F v) (borel (F v)))
    (ψv : AddChar (F v) Circle) (φ : (D.localCocycle v).Extension → ℂ)
    (u : (D.localCocycle v).Extension) : ℂ :=
  letI : MeasurableSpace (F v) := borel _
  ∫ Y : permutationInversions r (Fin.revPerm (n := r))⁻¹ → F v,
    φ (u * (sectionMap (D.localCocycle v)
          (GroupScheme.GeneralLinear.permGL (F v) (Fin.revPerm (n := r))))⁻¹ *
        kpLocalUpperUnipotentLift D hA v (weylInversionUnipotent Fin.revPerm Y)) *
      ((ψv (-simpleRootEntrySum (weylInversionMatrix Fin.revPerm Y)) : Circle) : ℂ)
    ∂(Measure.pi fun _ => μv)

/-- `μv` is a Haar measure on the completion `K_v` for which the ring `𝒪_v` of
`kpNumberFieldIntegralRings` has measure one. -/
def IsKPPlaceHaar (v : NumberFieldPlace K) (μv : @Measure (F v) (borel (F v))) : Prop :=
  letI : MeasurableSpace (F v) := borel _
  μv.IsAddHaarMeasure ∧ μv (kpNumberFieldIntegralRings v : Set (F v)) = 1

/-- At a finite place the ring `𝒪_v` is compact. -/
theorem isCompact_kpNumberFieldIntegralRings_inl (v : Langlands.Global.FinitePlace K) :
    IsCompact (kpNumberFieldIntegralRings (.inl v) : Set (F (.inl v))) := by
  let e := finitePlaceCompletionContinuousMulEquiv v
  have h : (kpNumberFieldIntegralRings (.inl v) : Set (F (.inl v))) =
      e.symm '' (v.adicCompletionIntegers K : Set (v.adicCompletion K)) := by
    ext x
    change (x : (HeightOneSpectrum.adicAbv K v).Completion) ∈ kpNumberFieldIntegralRings (.inl v) ↔
      x ∈ e.toEquiv.symm '' (v.adicCompletionIntegers K : Set (v.adicCompletion K))
    rw [e.toEquiv.image_symm_eq_preimage]
    exact ((finitePlaceCompletionRingEquiv_mem_integers_iff v x).trans
      ((finitePlaceCompletion_mem_integers_iff_norm_le_one (HeightOneSpectrum.adicAbv K v)
        (HeightOneSpectrum.isNonarchimedean_adicAbv K v) x).trans
          (mem_kpNumberFieldIntegralRings_iff_norm v x).symm)).symm
  rw [h]
  exact (Langlands.Global.isCompact_adicCompletionIntegers K v).image e.symm.continuous

/-- At a finite place there is a Haar measure on `K_v` for which `𝒪_v` has measure one. -/
theorem exists_isKPPlaceHaar (v : Langlands.Global.FinitePlace K) :
    ∃ μv : @Measure (F (.inl v)) (borel (F (.inl v))), IsKPPlaceHaar (.inl v) μv := by
  let _ : MeasurableSpace (F (.inl v)) := borel _
  have : BorelSpace (F (.inl v)) := ⟨rfl⟩
  let K₀ : TopologicalSpace.PositiveCompacts (F (.inl v)) :=
    ⟨⟨kpNumberFieldIntegralRings (.inl v), isCompact_kpNumberFieldIntegralRings_inl v⟩, by
      change (interior (kpNumberFieldIntegralRings (.inl v) : Set (F (.inl v)))).Nonempty
      rw [(isOpen_kpNumberFieldIntegralRings (.inl v)).interior_eq]
      exact ⟨0, zero_mem _⟩⟩
  exact ⟨Measure.addHaarMeasure K₀, inferInstance, Measure.addHaarMeasure_self⟩

end Local

end Langlands.KazhdanPatterson
