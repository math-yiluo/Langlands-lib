import Langlands.Galois.RestrictedRamification.PlaceEmbeddings
import Langlands.Galois.Local.InertiaFixedFieldStrictTrait
import Langlands.Global.FiniteCompletionIntegers
import Mathlib.NumberTheory.RamificationInertia.Galois
import Mathlib.FieldTheory.Galois.IsGaloisGroup
import Mathlib.RingTheory.Valuation.LocalSubring

/-! # A local inertia test for unramifiedness of a Galois number field -/

open scoped NumberField ValuativeRel WithZero
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsLocalRing
open Langlands.Global Langlands.Galois
open Langlands.LocalGalois.SepClosed

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

universe u

namespace Langlands.Stabilization.Ordinary

variable {F : Type u} [Field F] [NumberField F]

/-- Absolute inertia at the chosen completion of a number field. -/
noncomputable def finitePlaceInertia (v : FinitePlace F) :
    Subgroup (Field.absoluteGaloisGroup (FiniteCompletion F v)) :=
  letI : CharZero (FiniteCompletion F v) :=
    charZero_of_injective_algebraMap (algebraMap F (FiniteCompletion F v)).injective
  letI : ValuativeRel (FiniteCompletion F v) := FiniteCompletion.valuativeRel v
  letI : IsNonarchimedeanLocalField (FiniteCompletion F v) :=
    FiniteCompletion.isNonarchimedeanLocalField v
  Langlands.LocalGalois.absoluteInertia (FiniteCompletion F v)

/-- A map of integer rings into a DVR in which the ground prime generates
the maximal ideal rules out ramification above that prime in a Galois extension. -/
private theorem ramificationIdx_of_map_eq {L : Type u} [Field L] [NumberField L]
    [Algebra F L] [IsGalois F L] (v : FinitePlace F)
    {R : Type u} [CommRing R] [IsDomain R] [IsDiscreteValuationRing R]
    (f : 𝓞 L →+* R)
    (hf : v.asIdeal.map (f.comp (algebraMap (𝓞 F) (𝓞 L))) = maximalIdeal R)
    (Q : Ideal (𝓞 L)) [Q.IsPrime] [Q.LiesOver v.asIdeal] : Q.ramificationIdx (𝓞 F) = 1 := by
  let P := (maximalIdeal R).comap f
  have hP : P.IsPrime := Ideal.comap_isPrime f (maximalIdeal R)
  rw [← Ideal.map_map] at hf
  have hle : v.asIdeal.map (algebraMap (𝓞 F) (𝓞 L)) ≤ P := Ideal.map_le_iff_le_comap.mp hf.le
  have : P.LiesOver v.asIdeal := ⟨v.isMaximal.eq_of_le
    (Ideal.comap_isPrime (algebraMap (𝓞 F) (𝓞 L)) P).ne_top
    (Ideal.map_le_iff_le_comap.mp hle)⟩
  rw [Ideal.ramificationIdx_eq_of_isGaloisGroup v.asIdeal Q P Gal(L/F),
    ← Ideal.ramificationIdx'_eq_ramificationIdx v.asIdeal P v.ne_bot]
  by_contra h
  have hsq := Ideal.map_mono (f := f) ((Ideal.ramificationIdx'_ne_one_iff hle).mp h)
  rw [hf, Ideal.map_pow] at hsq
  have hmax : P.map f ≤ maximalIdeal R := Ideal.map_comap_le
  have hlt := Ideal.pow_lt_self (maximalIdeal R) (IsDiscreteValuationRing.not_a_field R)
    (maximalIdeal.isMaximal R).ne_top 2 le_rfl
  exact hlt.not_ge (hsq.trans (Ideal.pow_right_mono hmax 2))

/-- The extension of a nonzero prime to the completed integers is their maximal ideal. -/
private theorem map_eq_adicMaximalIdeal (v : FinitePlace F) :
    v.asIdeal.map (algebraMap (𝓞 F) (v.adicCompletionIntegers F)) =
      maximalIdeal (v.adicCompletionIntegers F) := by
  have hval (x : 𝓞 F) : Valued.v ((algebraMap (𝓞 F) (v.adicCompletionIntegers F) x :
      v.adicCompletionIntegers F) : FiniteCompletion F v) = v.intValuation x :=
    (valuedAdicCompletion_eq_valuation (K := F) v x).trans (valuation_of_algebraMap v x)
  apply le_antisymm
  · apply Ideal.map_le_iff_le_comap.mpr
    intro x hx
    rw [Ideal.mem_comap]
    apply (Valuation.mem_maximalIdeal_iff (v.adicCompletion F) Valued.v).mpr
    exact (hval x).trans_lt ((v.intValuation_lt_one_iff_mem x).mpr hx)
  obtain ⟨π, hπ⟩ := v.intValuation_exists_uniformizer
  let t := algebraMap (𝓞 F) (v.adicCompletionIntegers F) π
  have ht : (Valued.v : Valuation (FiniteCompletion F v) ℤᵐ⁰).IsUniformizer
      (t : FiniteCompletion F v) := by
    rw [Valuation.IsUniformizer.iff,
      Valuation.IsRankOneDiscrete.generator_eq_exp_neg_one_of_surjective
        (v.valuedAdicCompletion_surjective F)]
    exact (hval π).trans hπ
  have hgen : maximalIdeal (v.adicCompletionIntegers F) = Ideal.span {t} :=
    Valuation.IsUniformizer.is_generator (π := t) ht
  rw [hgen, Ideal.span_singleton_le_iff_mem]
  have hπv : π ∈ v.asIdeal :=
    (v.intValuation_lt_one_iff_mem π).mp ((hval π).symm.trans_lt ht.val_lt_one)
  exact Ideal.mem_map_of_mem _ hπv

/-- An integer maps into every valuation ring of the target field by integrality over `ℤ`. -/
private theorem integer_mem_valuationSubring {L E : Type u} [Field L] [Field E]
    (W : ValuationSubring E) (j : L →+* E) (a : 𝓞 L) : j (algebraMap (𝓞 L) L a) ∈ W := by
  have hi : IsIntegral ℤ (j (algebraMap (𝓞 L) L a)) :=
    map_isIntegral_int j (NumberField.RingOfIntegers.isIntegral_coe a)
  obtain ⟨y, hy⟩ := IsIntegrallyClosed.algebraMap_eq_of_integral (hi.tower_top (A := W))
  rw [← hy]
  exact y.property

/-- If mapped local inertia fixes the given field, there is a prime over the given
place of ramification index one. Galois conjugacy gives the result at every prime. -/
theorem ramificationIdx_of_inertia_le (v : FinitePlace F)
    (i : AlgebraicClosure F →ₐ[F] AlgebraicClosure (FiniteCompletion F v))
    (E : IntermediateField F (AlgebraicClosure F)) [NumberField E] [IsGalois F E]
    (h : (finitePlaceInertia v).map (decompositionMonoidHom (FiniteCompletion F v) i) ≤
      (E.fixingSubgroup : Subgroup (Field.absoluteGaloisGroup F)))
    (Q : Ideal (𝓞 E)) [Q.IsPrime] [Q.LiesOver v.asIdeal] : Q.ramificationIdx (𝓞 F) = 1 := by
  let K := FiniteCompletion F v
  let : CharZero K := charZero_of_injective_algebraMap (algebraMap F K).injective
  let : ValuativeRel K := FiniteCompletion.valuativeRel v
  let : IsNonarchimedeanLocalField K := FiniteCompletion.isNonarchimedeanLocalField v
  let C := absoluteInertiaFixedField K (AlgebraicClosure K)
  let W := absoluteInertiaFixedFieldIntegers K (AlgebraicClosure K)
  obtain ⟨hW, _, _, hm⟩ := inertiaFixedFieldStrictTrait K (AlgebraicClosure K)
  let : IsDiscreteValuationRing W := hW
  have hi (x : E) : i x ∈ C := by
    apply (IntermediateField.mem_fixedField_iff (absoluteInertia K (AlgebraicClosure K)) (i x)).mpr
    intro σ hσ
    have hs : decompositionMonoidHom K i σ ∈ E.fixingSubgroup := h ⟨σ, hσ, rfl⟩
    have he := decompositionMonoidHom_apply i σ (x : AlgebraicClosure F)
    exact he.symm.trans (congrArg i ((IntermediateField.mem_fixingSubgroup_iff E _).mp hs x x.2))
  let j : E →+* C := (i.toRingHom.comp E.val.toRingHom).codRestrict C hi
  let f : 𝓞 E →+* W := (j.comp (algebraMap (𝓞 E) E)).codRestrict W
    (integer_mem_valuationSubring W j)
  let e : v.adicCompletionIntegers F ≃+* 𝒪[K] := (FiniteCompletion.canonicalIntegersEquiv v).symm
  have hc : f.comp (algebraMap (𝓞 F) (𝓞 E)) =
      (algebraMap 𝒪[K] W).comp (e.toRingHom.comp (algebraMap (𝓞 F) (v.adicCompletionIntegers F))) := by
    refine RingHom.ext fun x => Subtype.ext (Subtype.ext ?_)
    change i (algebraMap E (AlgebraicClosure F)
      (algebraMap (𝓞 E) E (algebraMap (𝓞 F) (𝓞 E) x))) =
      algebraMap K (AlgebraicClosure K) (algebraMap F K (algebraMap (𝓞 F) F x))
    rw [← IsScalarTower.algebraMap_apply (𝓞 F) (𝓞 E) E,
      IsScalarTower.algebraMap_apply (𝓞 F) F E,
      ← IsScalarTower.algebraMap_apply F E (AlgebraicClosure F), i.commutes,
      IsScalarTower.algebraMap_apply F K (AlgebraicClosure K)]
  refine ramificationIdx_of_map_eq v f ?_ Q
  rw [hc, ← Ideal.map_map, ← Ideal.map_map, map_eq_adicMaximalIdeal]
  have he : (maximalIdeal (v.adicCompletionIntegers F)).map e.toRingHom = maximalIdeal 𝒪[K] :=
    IsLocalRing.map_ringEquiv_maximalIdeal e
  rw [he]
  exact hm

end Langlands.Stabilization.Ordinary
