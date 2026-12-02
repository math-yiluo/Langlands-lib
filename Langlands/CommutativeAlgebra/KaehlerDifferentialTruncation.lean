import Mathlib.RingTheory.Kaehler.TensorProduct
import Mathlib.RingTheory.Length
import Mathlib.RingTheory.LocalRing.MaximalIdeal.Basic
import Mathlib.RingTheory.Nakayama
import Mathlib.RingTheory.TensorProduct.Quotient

/-!
# Truncation of relative Kähler differentials
-/

open scoped TensorProduct

namespace Langlands.CommutativeAlgebra.KaehlerDifferentialTruncation

/-- A finite-length module over a local ring is annihilated by a power of its
maximal ideal. -/
theorem exists_pow_le_annihilator_of_length_ne_top
    {R M : Type*} [CommRing R] [IsLocalRing R] [AddCommGroup M] [Module R M]
    (hM : Module.length R M ≠ ⊤) :
    ∃ n : ℕ, IsLocalRing.maximalIdeal R ^ n ≤ Module.annihilator R M := by
  have hfinite : IsNoetherian R M ∧ IsArtinian R M :=
    isFiniteLength_iff_isNoetherian_isArtinian.mp (Module.length_ne_top_iff.mp hM)
  have : IsNoetherian R M := hfinite.1
  have : IsArtinian R M := hfinite.2
  let m := IsLocalRing.maximalIdeal R
  let P : ℕ →o (Submodule R M)ᵒᵈ :=
    ⟨fun n ↦ m ^ n • (⊤ : Submodule R M),
      fun _ _ h ↦ Submodule.smul_mono_left (Ideal.pow_le_pow_right h)⟩
  obtain ⟨n, hn⟩ := IsArtinian.monotone_stabilizes P
  have hstable : m ^ n • (⊤ : Submodule R M) ≤ m • (m ^ n • ⊤) := by
    rw [← Submodule.mul_smul, ← pow_succ']
    exact le_of_eq (hn n.succ n.le_succ)
  have hzero : m ^ n • (⊤ : Submodule R M) = ⊥ :=
    Submodule.eq_bot_of_le_smul_of_le_jacobson_bot m _ (IsNoetherian.noetherian _) hstable
      (IsLocalRing.maximalIdeal_le_jacobson ⊥)
  exact ⟨n, by rwa [← Submodule.annihilator_top, Submodule.le_annihilator_iff]⟩

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

attribute [local instance] Algebra.TensorProduct.rightAlgebra

/-- If `I B` annihilates the relative differentials of `B` over `A`, quotienting
both rings by `I` preserves the length of the module of relative differentials. -/
theorem length_quotient_eq (I : Ideal A)
    (h : I.map (algebraMap A B) ≤ Module.annihilator B Ω[B⁄A]) :
    letI : Algebra (A ⧸ I) (B ⧸ I.map (algebraMap A B)) :=
      Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map
    Module.length (B ⧸ I.map (algebraMap A B))
      Ω[(B ⧸ I.map (algebraMap A B))⁄(A ⧸ I)] = Module.length B Ω[B⁄A] := by
  let J := I.map (algebraMap A B)
  let : Algebra (A ⧸ I) (B ⧸ J) :=
    Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map
  have : IsScalarTower A (A ⧸ I) (B ⧸ J) :=
    IsScalarTower.of_algebraMap_eq fun _ ↦ rfl
  have : Algebra.IsPushout A (A ⧸ I) B (B ⧸ J) := by
    refine Algebra.IsPushout.of_equiv
      (Algebra.TensorProduct.quotIdealMapEquivQuotTensor B I).symm ?_
    ext b
    change (Algebra.TensorProduct.quotIdealMapEquivQuotTensor B I).symm
      ((1 : A ⧸ I) ⊗ₜ[A] b) = Ideal.Quotient.mk J b
    rw [AlgEquiv.symm_apply_eq, Algebra.TensorProduct.quotIdealMapEquivQuotTensor_mk]
  have hJ : J • (⊤ : Submodule B Ω[B⁄A]) = ⊥ :=
    Submodule.le_annihilator_iff.mp (by simpa only [Submodule.annihilator_top] using h)
  let e : (B ⧸ J) ⊗[B] Ω[B⁄A] ≃ₗ[B] Ω[B⁄A] :=
    TensorProduct.quotTensorEquivQuotSMul _ J ≪≫ₗ Submodule.quotEquivOfEqBot _ hJ
  have equot := KaehlerDifferential.tensorKaehlerEquiv A (A ⧸ I) B (B ⧸ J)
  exact (Module.length_eq_of_surjective
    (S := B) (M := Ω[(B ⧸ J)⁄(A ⧸ I)]) Ideal.Quotient.mk_surjective).symm.trans
    (((equot.restrictScalars B).symm.trans e).length_eq)

section Comparison

variable {C D : Type*} [CommRing C] [CommRing D]
  [Algebra C D] [Algebra A C] [Algebra B D] [Algebra A D]
  [IsScalarTower A C D] [IsScalarTower A B D]

private theorem isPushout_of_bijective (hAC : Function.Bijective (algebraMap A C))
    (hBD : Function.Bijective (algebraMap B D)) : Algebra.IsPushout A C B D := by
  let eAC : A ≃ₐ[A] C := AlgEquiv.ofBijective (Algebra.ofId A C) hAC
  let eBD : B ≃ₐ[A] D := AlgEquiv.ofBijective (IsScalarTower.toAlgHom A B D) hBD
  let e : C ⊗[A] B ≃ₗ[A] D :=
    TensorProduct.congr eAC.toLinearEquiv.symm (LinearEquiv.refl A B) ≪≫ₗ
      TensorProduct.lid A B ≪≫ₗ eBD.toLinearEquiv
  constructor
  apply IsTensorProduct.of_equiv e
  intro c b
  obtain ⟨a, rfl⟩ := eAC.surjective c
  change e (eAC a ⊗ₜ[A] b) = eAC a • algebraMap B D b
  simp only [e, LinearEquiv.trans_apply, TensorProduct.congr_tmul,
    AlgEquiv.coe_symm_toLinearEquiv, AlgEquiv.symm_apply_apply,
    AlgEquiv.coe_toLinearEquiv, LinearEquiv.refl_apply, TensorProduct.lid_tmul]
  change algebraMap B D (a • b) = (algebraMap A C a) • algebraMap B D b
  rw [Algebra.smul_def a b, Algebra.smul_def (algebraMap A C a), map_mul,
    ← IsScalarTower.algebraMap_apply A B D, ← IsScalarTower.algebraMap_apply A C D]

/-- A commutative square whose horizontal maps are bijective identifies the
lengths of the modules of relative differentials for its two vertical maps. -/
theorem length_eq_of_bijective (hAC : Function.Bijective (algebraMap A C))
    (hBD : Function.Bijective (algebraMap B D)) :
    Module.length B Ω[B⁄A] = Module.length D Ω[D⁄C] := by
  have : Algebra.IsPushout A C B D := isPushout_of_bijective hAC hBD
  let eBD : B ≃ₐ[B] D := AlgEquiv.ofBijective (Algebra.ofId B D) hBD
  let e : D ⊗[B] Ω[B⁄A] ≃ₗ[B] Ω[B⁄A] :=
    TensorProduct.congr eBD.toLinearEquiv.symm (LinearEquiv.refl _ _) ≪≫ₗ
      TensorProduct.lid B Ω[B⁄A]
  let eΩ := e.symm.trans ((KaehlerDifferential.tensorKaehlerEquiv A C B D).restrictScalars B)
  exact eΩ.length_eq.trans (Module.length_eq_of_surjective hBD.surjective)

/-- In a commutative square, the two vertical maps have relative differentials of
the same length if quotienting by the extensions of `I` makes both horizontal maps
bijective and those extensions kill the relative differentials. -/
theorem length_eq_of_truncations (I : Ideal A)
    (hB : I.map (algebraMap A B) ≤ Module.annihilator B Ω[B⁄A])
    (hD : I.map (algebraMap A D) ≤ Module.annihilator D Ω[D⁄C])
    (hAC : Function.Bijective
      (Ideal.quotientMap (I.map (algebraMap A C)) (algebraMap A C) Ideal.le_comap_map))
    (hBD : Function.Bijective
      (Ideal.quotientMap ((I.map (algebraMap A B)).map (algebraMap B D))
        (algebraMap B D) Ideal.le_comap_map)) :
    Module.length B Ω[B⁄A] = Module.length D Ω[D⁄C] := by
  let J := I.map (algebraMap A B)
  let K := I.map (algebraMap A C)
  let L := K.map (algebraMap C D)
  have hL : L = I.map (algebraMap A D) := by
    change (I.map (algebraMap A C)).map (algebraMap C D) = _
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq A C D]
  have hJL : J.map (algebraMap B D) = L := by
    change (I.map (algebraMap A B)).map (algebraMap B D) = _
    rw [Ideal.map_map, ← IsScalarTower.algebraMap_eq A B D, hL]
  have hAD : I ≤ L.comap (algebraMap A D) :=
    Ideal.map_le_iff_le_comap.mp hL.ge
  have hBDle : J ≤ L.comap (algebraMap B D) :=
    Ideal.map_le_iff_le_comap.mp hJL.le
  let : Algebra (A ⧸ I) (B ⧸ J) :=
    Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map
  let : Algebra (A ⧸ I) (C ⧸ K) :=
    Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map
  let : Algebra (C ⧸ K) (D ⧸ L) :=
    Ideal.Quotient.algebraQuotientOfLEComap Ideal.le_comap_map
  let : Algebra (A ⧸ I) (D ⧸ L) :=
    Ideal.Quotient.algebraQuotientOfLEComap hAD
  let : Algebra (B ⧸ J) (D ⧸ L) :=
    Ideal.Quotient.algebraQuotientOfLEComap hBDle
  have : IsScalarTower (A ⧸ I) (C ⧸ K) (D ⧸ L) := by
    apply IsScalarTower.of_algebraMap_eq
    rintro ⟨a⟩
    change Ideal.Quotient.mk L (algebraMap A D a) =
      Ideal.Quotient.mk L (algebraMap C D (algebraMap A C a))
    rw [IsScalarTower.algebraMap_apply A C D]
  have : IsScalarTower (A ⧸ I) (B ⧸ J) (D ⧸ L) := by
    apply IsScalarTower.of_algebraMap_eq
    rintro ⟨a⟩
    change Ideal.Quotient.mk L (algebraMap A D a) =
      Ideal.Quotient.mk L (algebraMap B D (algebraMap A B a))
    rw [IsScalarTower.algebraMap_apply A B D]
  have hBD' : Function.Bijective (algebraMap (B ⧸ J) (D ⧸ L)) := by
    have hcomp : algebraMap (B ⧸ J) (D ⧸ L) = (Ideal.quotEquivOfEq hJL).toRingHom.comp
        (Ideal.quotientMap _ (algebraMap B D) Ideal.le_comap_map) := by
      apply RingHom.ext
      rintro ⟨b⟩
      rfl
    rw [hcomp]
    exact (Ideal.quotEquivOfEq hJL).bijective.comp hBD
  exact (length_quotient_eq I hB).symm.trans <|
    (length_eq_of_bijective hAC hBD').trans (length_quotient_eq K (hL.le.trans hD))

end Comparison

end Langlands.CommutativeAlgebra.KaehlerDifferentialTruncation
