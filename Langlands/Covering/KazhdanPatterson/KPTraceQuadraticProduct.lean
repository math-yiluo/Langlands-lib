import Langlands.Covering.KazhdanPatterson.MetaplecticStarMap
import Langlands.KTheory.NumberFieldHilbertSteinberg
import Langlands.KTheory.HilbertNormResidueQuadraticProof

/-! # Quadratic signs and grouping by places -/

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson

open Filter NumberField IsDedekindDomain GlobalClassFieldTheory.Reciprocity LocalClassField KTheory
open scoped Classical
attribute [local instance] finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

variable {K : Type} [Field K] [NumberField K]

private theorem twoRoots (K : Type) [Field K] [NumberField K] : (primitiveRoots 2 K).Nonempty :=
  ⟨-1, (mem_primitiveRoots (by decide)).mpr (IsPrimitiveRoot.neg_one 0 (by decide))⟩

private def signEquiv (K : Type) [Field K] [NumberField K] : ℤˣ ≃* rootsOfUnity 2 K := by
  refine MulEquiv.ofBijective (kpSignRootOfUnity (by decide)) ⟨?_, ?_⟩
  · intro a b h
    apply Units.ext
    apply Int.cast_injective (α := K)
    exact congrArg (fun z : rootsOfUnity 2 K => (z.val : K)) h
  · intro z
    have hz : (z.val : K) ^ 2 = 1 := by
      rw [← Units.val_pow_eq_pow_val, (mem_rootsOfUnity _ _).mp z.property, Units.val_one]
    rcases sq_eq_one_iff.mp hz with h | h
    · refine ⟨1, ?_⟩
      rw [map_one]
      exact Subtype.ext (Units.ext h.symm)
    · refine ⟨-1, Subtype.ext (Units.ext ?_)⟩
      change (((-1 : ℤˣ) : ℤ) : K) = (z.val : K)
      simp [h]

/-- The order-two Hilbert pairing of principal units, valued in signs. -/
def kpTraceQuadraticSign (a b : Kˣ) (v : NumberFieldPlace K) : ℤˣ :=
  (signEquiv K).symm (placeSteinbergSymbol (twoRoots K) v
    (Units.map (algebraMap K (placeCompletion K v)).toMonoidHom a)
    (Units.map (algebraMap K (placeCompletion K v)).toMonoidHom b))

theorem kpTraceQuadraticSign_product (a b : Kˣ) :
    (∏ᶠ v, kpTraceQuadraticSign a b v) = 1 := by
  unfold kpTraceQuadraticSign
  rw [← MulEquiv.map_finprod, finprod_placeSteinbergSymbol, map_one]

theorem kpTraceQuadraticSign_finite (a b : Kˣ) :
    Function.HasFiniteMulSupport (kpTraceQuadraticSign a b) := by
  apply eventually_cofinite.mp
  filter_upwards [eventually_placeSteinbergSymbol_units (twoRoots K),
    eventually_units_map_mem_placeUnits a, eventually_units_map_mem_placeUnits b] with v hv ha hb
  rw [kpTraceQuadraticSign, hv _ ha _ hb, map_one]

set_option quotPrecheck false
variable (v : HeightOneSpectrum (𝓞 K))
local notation "F" => (HeightOneSpectrum.adicAbv K v).Completion

local instance : CharZero F := charZero_of_injective_algebraMap (algebraMap K F).injective
theorem kpTraceQuadraticSign_inl (a b : Kˣ) :
    kpTraceQuadraticSign a b (.inl v) = hilbertSymbol F
      (Units.map (algebraMap K F).toMonoidHom a) (Units.map (algebraMap K F).toMonoidHom b) := by
  apply (signEquiv K).injective
  rw [kpTraceQuadraticSign, MulEquiv.apply_symm_apply]
  apply Subtype.ext
  apply Units.ext
  apply (algebraMap K F).injective
  change algebraMap K F ((finiteHilbertSymbol (twoRoots K) v a b : Kˣ) : K) =
    algebraMap K F ((hilbertSymbol F (Units.map (algebraMap K F).toMonoidHom a)
      (Units.map (algebraMap K F).toMonoidHom b) : ℤ) : K)
  rw [algebraMap_finiteHilbertSymbol, hilbertNormResidue_quadratic, map_intCast]

/-- Regroup the quadratic signs by any map on places, in particular restriction. -/
theorem kpTraceQuadraticSign_group {ι : Type} (p : NumberFieldPlace K → ι) (a b : Kˣ) :
    Function.HasFiniteMulSupport (fun i => ∏ᶠ v ∈ {w | p w = i}, kpTraceQuadraticSign a b v) ∧
    (∏ᶠ i, ∏ᶠ v ∈ {w | p w = i}, kpTraceQuadraticSign a b v) = 1 := by
  let hf := kpTraceQuadraticSign_finite a b
  have hs : Function.mulSupport (fun i => ∏ᶠ v ∈ {w | p w = i}, kpTraceQuadraticSign a b v) ⊆
      (hf.toFinset.image p : Finset ι) := by
    intro i hi
    by_contra h
    apply hi
    dsimp only
    rw [finprod_mem_eq_prod_filter _ _ hf]
    apply Finset.prod_eq_one
    intro v hv
    obtain ⟨h₁, h₂⟩ := Finset.mem_filter.mp hv
    exact (h (Finset.mem_image.mpr ⟨v, h₁, h₂⟩)).elim
  refine ⟨(Finset.finite_toSet _).subset hs, ?_⟩
  rw [finprod_eq_prod_of_mulSupport_subset _ hs, ← kpTraceQuadraticSign_product a b,
    finprod_eq_prod _ hf, ← Finset.prod_fiberwise_of_maps_to
      (g := p) (t := hf.toFinset.image p) (fun _ hv => Finset.mem_image_of_mem p hv)]
  exact Finset.prod_congr rfl fun i _ => finprod_mem_eq_prod_filter _ {w | p w = i} hf

end Langlands.KazhdanPatterson
