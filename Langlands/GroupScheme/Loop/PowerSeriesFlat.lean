import StacksFrontier.RingTheory.Flat.RegularSequence
import Mathlib.RingTheory.PowerSeries.Ideal
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.RingHom.FaithfullyFlat

/-! # Faithfully flat change of coefficients in power series -/

namespace Langlands.GroupScheme.Loop

private theorem flat_of_jacobson {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    [IsNoetherianRing R] [IsNoetherianRing S] (I : Ideal R)
    (hj : I.map (algebraMap R S) ≤ Ideal.jacobson ⊥)
    (hinj : Function.Injective (I.subtype.rTensor S))
    (hflat : Module.Flat (R ⧸ I) (S ⧸ (I • (⊤ : Submodule R S)))) : Module.Flat R S := by
  apply Module.flat_of_isLocalized_maximal S S (fun q _ => Localization.AtPrime q)
    (fun q _ => Algebra.linearMap S (Localization.AtPrime q))
  intro q hq
  let p := q.comap (algebraMap R S)
  let A := Localization.AtPrime p
  let B := Localization.AtPrime q
  let : Algebra A B := (Localization.localRingHom p q (algebraMap R S) rfl).toAlgebra
  have : IsLocalHom (algebraMap A B) :=
    Localization.isLocalHom_localRingHom p q (algebraMap R S) rfl
  have : IsScalarTower R A B := IsScalarTower.of_algebraMap_eq fun r => by
    rw [IsScalarTower.algebraMap_apply R S B]
    exact (Localization.localRingHom_to_map p q (algebraMap R S) rfl r).symm
  have hIq : I.map (algebraMap R S) ≤ q := hj.trans (sInf_le ⟨bot_le, hq⟩)
  have hIA : I.map (algebraMap R A) ≠ ⊤ := by
    apply ne_top_of_le_ne_top (IsLocalRing.maximalIdeal.isMaximal A).ne_top
    rw [← Localization.AtPrime.map_eq_maximalIdeal]
    exact Ideal.map_mono (Ideal.map_le_iff_le_comap.mp hIq)
  have hB : Module.Flat A B := by
    apply Module.Flat.of_rTensor_subtype_injective_of_flat_quotient B B _ hIA
    · apply Ideal.rTensor_subtype_map_injective A I B
      rw [← LinearMap.lTensor_inj_iff_rTensor_inj] at hinj ⊢
      apply Stacks.Flat.LocalCriterion.lTensor_injective_of_isLocalizedModule q.primeCompl
        (Algebra.linearMap S B) I.subtype
      intro z hz
      exact ⟨1, by rw [hinj (hz.trans (map_zero _).symm), smul_zero]⟩
    · apply Stacks.Flatness.flat_quotient_map_of_isLocalization p.primeCompl A I B
      exact Stacks.Flat.LocalCriterion.flat_quotient_of_isLocalizedModule I q.primeCompl
        (Algebra.linearMap S B) hflat
  have : Module.Flat R A := IsLocalization.flat A p.primeCompl
  exact Module.Flat.trans R A B

open PowerSeries

variable {A B : Type*} [CommRing A] [CommRing B]

private theorem ker_cc (A : Type*) [CommRing A] :
    RingHom.ker (constantCoeff (R := A)) = Ideal.span {X} := by
  ext
  rw [RingHom.mem_ker, Ideal.mem_span_singleton, X_dvd_iff]

private theorem cc_surj (A : Type*) [CommRing A] :
    Function.Surjective (constantCoeff (R := A)) := fun a => ⟨C a, constantCoeff_C a⟩

private theorem cc_map (f : A →+* B) :
    constantCoeff.comp (PowerSeries.map f) = f.comp constantCoeff := by
  ext x
  simp only [RingHom.comp_apply, ← coeff_zero_eq_constantCoeff, coeff_map]

private theorem flat_series [IsNoetherianRing A] [IsNoetherianRing B]
    (f : A →+* B) (hf : f.Flat) : (PowerSeries.map f).Flat := by
  let : Algebra (PowerSeries A) (PowerSeries B) := (PowerSeries.map f).toAlgebra
  let I := RingHom.ker (constantCoeff (R := A))
  have hm : I.map (algebraMap _ (PowerSeries B)) = Ideal.span {X} := by
    change Ideal.map (PowerSeries.map f) _ = _
    rw [show I = _ from ker_cc A, Ideal.map_span, Set.image_singleton, map_X]
  apply flat_of_jacobson (S := PowerSeries B) I
  · rw [hm, Ideal.span_singleton_le_iff_mem, Ideal.mem_jacobson_bot]
    intro y
    simp [isUnit_iff_constantCoeff]
  · rw [show I = _ from ker_cc A]
    apply Stacks.Flatness.RegularParameters.rTensor_subtype_span_singleton_injective_of_isSMulRegular
    intro x y h
    change PowerSeries.map f X * x = PowerSeries.map f X * y at h
    rw [map_X] at h
    exact X_mul_injective h
  let e := RingHom.quotientKerEquivOfSurjective (cc_surj A)
  let : Algebra (PowerSeries A ⧸ I) B := (f.comp e.toRingHom).toAlgebra
  let : Module (PowerSeries A) (PowerSeries B) := Algebra.toModule
  let : Algebra (PowerSeries A) B := (f.comp constantCoeff).toAlgebra
  have : IsScalarTower (PowerSeries A) (PowerSeries A ⧸ I) B :=
    by
      constructor
      intro r q b
      obtain ⟨s, rfl⟩ := Ideal.Quotient.mk_surjective q
      change f (constantCoeff (r * s)) * b = f (constantCoeff r) * (f (constantCoeff s) * b)
      rw [map_mul, map_mul, mul_assoc]
  have : Module.Flat (PowerSeries A ⧸ I) B :=
    (RingHom.Flat.of_bijective (f := e.toRingHom) e.bijective).comp hf
  let c : PowerSeries B →ₗ[PowerSeries A] B :=
    { toFun := constantCoeff
      map_add' := map_add _
      map_smul' := fun r z => by
        change constantCoeff (PowerSeries.map f r * z) = f (constantCoeff r) * constantCoeff z
        rw [map_mul]
        exact congrArg (· * constantCoeff z) (RingHom.congr_fun (cc_map f) r) }
  have hk : I • (⊤ : Submodule (PowerSeries A) (PowerSeries B)) = LinearMap.ker c := by
    rw [Ideal.smul_top_eq_map, hm, ← ker_cc B]
    rfl
  exact Module.Flat.of_linearEquiv
    (((Submodule.quotEquivOfEq _ _ hk).trans
      (c.quotKerEquivOfSurjective (cc_surj B))).extendScalarsOfSurjective
      Ideal.Quotient.mk_surjective)

/-- Faithfully flat coefficient maps between Noetherian rings induce faithfully flat
maps on power series rings. -/
theorem faithfullyFlat_powerSeries_map [IsNoetherianRing A] [IsNoetherianRing B]
    (f : A →+* B) (hf : f.FaithfullyFlat) : (PowerSeries.map f).FaithfullyFlat := by
  let : Algebra (PowerSeries A) (PowerSeries B) := (PowerSeries.map f).toAlgebra
  let : Algebra A B := f.toAlgebra
  have : Module.FaithfullyFlat A B := hf
  have : Module.Flat (PowerSeries A) (PowerSeries B) := flat_series f hf.flat
  change Module.FaithfullyFlat (PowerSeries A) (PowerSeries B)
  rw [Module.FaithfullyFlat.iff_flat_and_ideal_smul_eq_top]
  refine ⟨inferInstance, fun J hJ => ?_⟩
  rw [Ideal.smul_top_eq_map, Submodule.restrictScalars_eq_top_iff] at hJ
  change J.map (PowerSeries.map f) = ⊤ at hJ
  have hC : J.map constantCoeff = ⊤ := by
    apply Ideal.map_injective_of_faithfullyFlat (B := B)
    change (J.map constantCoeff).map f = _
    rw [Ideal.map_map, ← cc_map, ← Ideal.map_map, hJ, Ideal.map_top, Ideal.map_top]
  obtain ⟨x, hx, hx1⟩ := (Ideal.mem_map_iff_of_surjective constantCoeff (cc_surj A)).mp
    (show (1 : A) ∈ J.map constantCoeff by rw [hC]; trivial)
  exact J.eq_top_of_isUnit_mem hx (isUnit_iff_constantCoeff.mpr (hx1.symm ▸ isUnit_one))

end Langlands.GroupScheme.Loop
