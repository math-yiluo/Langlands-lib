import Langlands.Galois.Local.SeparableUnramifiedFiniteArithmetic
import Mathlib.RingTheory.DiscreteValuationRing.TFAE

/-! # Spectral integer rings of finite field extensions -/

noncomputable section

open IsLocalRing

namespace Langlands.LocalGalois

set_option autoImplicit false

variable {K L M : Type*} [NontriviallyNormedField K] [IsUltrametricDist K] [CompleteSpace K]
  [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]

instance finiteExtensionIntegers_isDiscreteValuationRing [IsDiscreteValuationRing (baseIntegers K)]
    [FiniteDimensional K L] [Algebra.IsSeparable K L] :
    IsDiscreteValuationRing (extensionIntegers K L) := by
  have : IsDedekindDomain (extensionIntegers K L) :=
    IsIntegralClosure.isDedekindDomain (baseIntegers K) K L (extensionIntegers K L)
  refine {
    toIsPrincipalIdealRing := inferInstance
    toIsLocalRing := inferInstance
    not_a_field' := ?_ }
  obtain ⟨π, hπ⟩ := IsDiscreteValuationRing.exists_irreducible (baseIntegers K)
  have hmem : algebraMap (baseIntegers K) (extensionIntegers K L) π ∈
      maximalIdeal (extensionIntegers K L) :=
    fun h ↦ hπ.not_isUnit (isUnit_of_map_unit _ π h)
  intro hbot
  rw [hbot, Ideal.mem_bot] at hmem
  have hz : algebraMap K L (π : K) = 0 := congrArg Subtype.val hmem
  exact hπ.ne_zero (Subtype.ext ((algebraMap K L).injective (hz.trans (map_zero _).symm)))

variable [Field M] [Algebra K M] [Algebra.IsAlgebraic K M]

omit [IsUltrametricDist K] [CompleteSpace K] [Algebra.IsAlgebraic K L]
  [Algebra.IsAlgebraic K M] in
private theorem spectralNorm_apply_algHom (i : L →ₐ[K] M) (x : L) :
    spectralNorm K M (i x) = spectralNorm K L x := by
  rw [spectralNorm, minpoly.algHom_eq i i.injective, ← spectralNorm]

/-- The restriction of an embedding to the spectral integer rings. -/
def extensionIntegersMap (i : L →ₐ[K] M) :
    extensionIntegers K L →+* extensionIntegers K M :=
  (i.toRingHom.comp (extensionIntegers K L).subtype).codRestrict _ fun x ↦ by
    change spectralNorm K M (i (x : L)) ≤ 1
    rw [spectralNorm_apply_algHom]
    exact x.property

@[simp]
theorem extensionIntegersMap_coe (i : L →ₐ[K] M) (x : extensionIntegers K L) :
    (extensionIntegersMap i x : M) = i (x : L) := rfl

instance extensionIntegersMap_isLocalHom (i : L →ₐ[K] M) :
    IsLocalHom (extensionIntegersMap i) := by
  constructor
  intro x hx
  by_contra hn
  have h : spectralNorm K L (x : L) < 1 :=
    (Valuation.mem_maximalIdeal_iff L (spectralValuation K L)).mp hn
  have himg : extensionIntegersMap i x ∈ maximalIdeal (extensionIntegers K M) := by
    apply (Valuation.mem_maximalIdeal_iff M (spectralValuation K M)).mpr
    change spectralNorm K M (i (x : L)) < 1
    rwa [spectralNorm_apply_algHom]
  exact himg hx

end Langlands.LocalGalois
