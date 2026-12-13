import Langlands.BaseChange.Unitary.SimilitudeAmbientCyclicNorm
import Langlands.BaseChange.Unitary.SimilitudeTwistedGramLocalization

/-! # The norm of a Gram coordinate along the cyclic extension -/

noncomputable section

open Langlands.Global Langlands.GroupScheme.TensorGaloisPoint Langlands.Algebra
open scoped TensorProduct

namespace Langlands.BaseChange.Unitary.SimilitudeTorus

set_option autoImplicit false
set_option maxHeartbeats 600000

variable {k L R K P : Type} [Field k] [Field L] [Algebra k L] [CommRing R] [Algebra k R]
  [Field K] [Field P] [Algebra k K] [Algebra K P] [Algebra k P] [IsScalarTower k K P]
  {σ : L ≃ₐ[k] L} {l : ℕ} [FiniteDimensional k L]

local notation "ι" => cyclicInclusion k L R
local notation "τ" => coefficientConjugate k L R σ
local notation "F" => L ⊗[k] R

/-- The determinant norm on the cyclic factor of the fixed algebra. -/
def fixedOrbitNorm (k K L R : Type) [Field k] [Field K] [Field L] [CommRing R]
    [Algebra k K] [Algebra k L] [Algebra k R] [FiniteDimensional k L] :
    (FixedAlgebra k K (L ⊗[k] R))ˣ →* (FixedAlgebra k K R)ˣ :=
  (tensorNormUnits k L (FixedAlgebra k K R)).comp (cyclicExchange k K L R).toMonoidHom

local notation "N" => fixedOrbitNorm k K L R

private theorem fixedOrbitNorm_eq (h : IsCyclicAlgebra σ l) (d : (FixedAlgebra k K (F))ˣ) :
    fixedUnitMap K ι (N d) = cyclicOrbitProduct (fixedUnitMap K τ) l d := by
  let e := cyclicExchange k K L R
  apply e.injective
  refine (cyclicExchange_include _).trans ?_
  exact (cyclicOrbitProduct_left h (e d)).symm.trans
    (cyclicOrbitProduct_map e.toMonoidHom (s := fixedUnitMap K τ)
      (t := Units.map (coefficientConjugate k L (FixedAlgebra k K R) σ).toMonoidHom)
      cyclicExchange_sigma l d).symm

private theorem fixedOrbitNorm_include (h : IsCyclicAlgebra σ l)
    (hd : CyclicUnitDescent (fixedUnitMap K ι) (fixedUnitMap K τ) l)
    (a : (FixedAlgebra k K R)ˣ) : N (fixedUnitMap K ι a) = a ^ l := by
  apply hd.injective
  rw [fixedOrbitNorm_eq h, map_pow, cyclicOrbitProduct]
  simp only [Function.iterate_fixed (hd.fixed a), Finset.prod_const, Finset.card_range]

private theorem fixedOrbitNorm_resolution [FiniteDimensional K P] (h : IsCyclicAlgebra σ l)
    (hd : ResolutionDescent k K P L R σ l) (x : Ambient k K P (F)) :
    N (resolution k K P (F) x) ∈ (resolution k K P R).range := by
  let b := ambientExchange k K P L R x
  let z : Ambient k K P R :=
    ((centralizerFlatten k K P R).symm (tensorNormUnits k L (FixedAlgebra k P R) b.1),
      tensorNormUnits k L R x.2)
  have hz : IsAmbientCyclicNorm σ l z x := (isAmbientCyclicNorm_iff h z x).mpr
    ⟨((centralizerFlatten k K P R).apply_symm_apply _).symm, rfl⟩
  refine ⟨z, hd.2.injective ?_⟩
  rw [fixedOrbitNorm_eq h, ← resolution_map]
  unfold IsAmbientCyclicNorm at hz
  rw [← hz]
  exact cyclicOrbitProduct_map (resolution k K P (F)) (s := ambientMap τ)
    (t := fixedUnitMap K τ) (resolution_map τ) l x

private theorem fixedUnit_compose {S U : Type} [CommRing S] [Algebra k S] [CommRing U]
    [Algebra k U] (f : R →ₐ[k] S) (g : S →ₐ[k] U) (x : (FixedAlgebra k K R)ˣ) :
    fixedUnitMap K g (fixedUnitMap K f x) = fixedUnitMap K (g.comp f) x := by
  apply Units.ext
  change fixedMap K g (fixedMap K f x.val) = fixedMap K (g.comp f) x.val
  rw [fixedMap_comp]
  rfl

private theorem fixedOrbitNorm_map {S : Type} [CommRing S] [Algebra k S] (f : R →ₐ[k] S)
    (h : IsCyclicAlgebra σ l) (hd : CyclicUnitDescent (fixedUnitMap K (cyclicInclusion k L S))
      (fixedUnitMap K (coefficientConjugate k L S σ)) l) (d : (FixedAlgebra k K (F))ˣ) :
    fixedOrbitNorm k K L S (fixedUnitMap K (tensorMap k L f) d) = fixedUnitMap K f (N d) := by
  apply hd.injective
  have he : (cyclicInclusion k L S).comp f = (tensorMap k L f).comp ι := by
    ext x
    simp [cyclicInclusion, tensorMap]
  rw [fixedOrbitNorm_eq h, fixedUnit_compose, he, ← fixedUnit_compose, fixedOrbitNorm_eq h]
  symm
  apply cyclicOrbitProduct_map (s := fixedUnitMap K τ)
    (t := fixedUnitMap K (coefficientConjugate k L S σ))
  intro x
  rw [fixedUnit_compose, fixedUnit_compose, tensorMap_coefficientConjugate]

/-- The cyclic norm and the determinant norm of the fixed field commute. -/
theorem tensorNorm_fixedOrbitNorm [FiniteDimensional k K] (h : IsCyclicAlgebra σ l)
    (d : (FixedAlgebra k K (F))ˣ) :
    tensorNormUnits k K R (N d) = tensorNormUnits k L R (tensorNormUnits k K (F) d) := by
  have hi : Function.Injective (Units.map (ι).toMonoidHom) :=
    Units.map_injective (Algebra.TensorProduct.includeRight_injective (algebraMap k L).injective)
  apply hi
  refine (tensorNormUnits_naturality (ι) (N d)).symm.trans ?_
  change tensorNormUnits k K (F) (fixedUnitMap K ι (N d)) = _
  rw [fixedOrbitNorm_eq h, ← cyclicOrbitProduct_left h]
  exact cyclicOrbitProduct_map (tensorNormUnits k K (F)) (s := fixedUnitMap K τ)
    (t := Units.map (τ).toMonoidHom) (tensorNormUnits_naturality τ) l d

/-- Taking the product over the cyclic group kills the resolution correction
in the quotient and leaves the degree power of the coordinate. -/
theorem fixedOrbitNorm_coordinate [FiniteDimensional K P] (h : IsCyclicAlgebra σ l)
    (hd : ResolutionDescent k K P L R σ l) {x₀ x : Ambient k K P (F)}
    {d₀ : (FixedAlgebra k K (L ⊗[k] k))ˣ} {d : (FixedAlgebra k K (F))ˣ}
    {a : (FixedAlgebra k K R)ˣ}
    (hc : IsCyclicResolutionCoordinate (fixedUnitMap K ι) (ambientMap τ) (resolution k K P (F))
      x₀ (fixedUnitMap K (tensorMap k L (Algebra.ofId k R)) d₀) x d a) :
    (QuotientGroup.mk a : NormQuotient k K P R) ^ l =
      QuotientGroup.mk (N d) / normQuotientMap (Algebra.ofId k R)
        (QuotientGroup.mk (fixedOrbitNorm k K L k d₀) : NormQuotient k K P k) := by
  obtain ⟨w, _, hw⟩ := hc
  have he := congrArg (N) hw
  rw [map_mul, map_div, fixedOrbitNorm_include h hd.2, fixedOrbitNorm_map _ h hd.2] at he
  have ht := congrArg (fun z => (QuotientGroup.mk z : NormQuotient k K P R)) he
  rw [QuotientGroup.mk_mul, QuotientGroup.mk_div, QuotientGroup.mk_pow,
    (QuotientGroup.eq_one_iff _).mpr (fixedOrbitNorm_resolution h hd w)] at ht
  exact (_root_.one_mul ((QuotientGroup.mk a : NormQuotient k K P R) ^ l)).symm.trans ht

end Langlands.BaseChange.Unitary.SimilitudeTorus
