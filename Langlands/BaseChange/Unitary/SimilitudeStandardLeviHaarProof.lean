import Langlands.BaseChange.Unitary.SimilitudeStandardLeviHaar
import Langlands.BaseChange.Unitary.SimilitudeLeviIwasawa
import Langlands.BaseChange.Unitary.SimilitudeGroupTopology
import Langlands.BaseChange.Unitary.SimilitudeRegularClassDescription.OrdinaryClasses
import Langlands.Analysis.Local.ModularCharacterRegularityProof
import Langlands.Representation.Aubert.General.RationalLeviUnimodularityReduction
import Langlands.Representation.Unitary.CentralQuotientForm
import Batteries.Tactic.OpenPrivate

/-! # Unimodularity of the standard Levi subgroups -/

noncomputable section

set_option autoImplicit false

open MeasureTheory MeasureTheory.Measure Langlands.Shimura
open scoped Matrix NNReal Pointwise

open private adjoint_apply from Langlands.BaseChange.Unitary.SimilitudeSatake
open private volumeOneHaar from Langlands.BaseChange.Unitary.SimilitudeConstantTermDescent

namespace Langlands.BaseChange.Unitary

namespace SimilitudeModel

section Transpose

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel S n)

private def transposeUnit (x : C.H) : C.H where
  val w := (x.val w)ᵀ
  inv w := ((x⁻¹).val w)ᵀ
  val_inv := by
    funext w
    change (x.val w)ᵀ * ((x⁻¹).val w)ᵀ = 1
    rw [← Matrix.transpose_mul, show (x⁻¹).val w * x.val w = 1 from congrFun x.inv_val w,
      Matrix.transpose_one]
  inv_val := by
    funext w
    change ((x⁻¹).val w)ᵀ * (x.val w)ᵀ = 1
    rw [← Matrix.transpose_mul, show x.val w * (x⁻¹).val w = 1 from congrFun x.val_inv w,
      Matrix.transpose_one]

private theorem transposeUnit_mul (x y : C.H) :
    transposeUnit C (x * y) = transposeUnit C y * transposeUnit C x := by
  apply Units.ext
  funext w
  exact Matrix.transpose_mul _ _

private theorem transposeUnit_adjoint (x : C.H) :
    transposeUnit C (C.adjoint.units x) = C.adjoint.units (transposeUnit C x) := by
  apply Units.ext
  funext w i j
  change C.adjoint x.val w j i = C.adjoint (transposeUnit C x).val w i j
  rw [adjoint_apply, adjoint_apply]
  rfl

private theorem transposeUnit_scalar (s : Sˣ) :
    transposeUnit C (AlgebraInvolution.scalarUnits s) = AlgebraInvolution.scalarUnits s := by
  apply Units.ext
  funext w i j
  change C.scalarMatrix s.val w j i = C.scalarMatrix s.val w i j
  rw [C.scalarMatrix_apply, C.scalarMatrix_apply]
  by_cases hij : i = j
  · subst j
    rfl
  · rw [ite_eq_right (Ne.symm hij), ite_eq_right hij]

private def transposeSimilitude (g : C.G) : C.G :=
  C.ofSimilitude (transposeUnit C (C.matrixUnit g)) (C.multiplier g) (by
    rw [← transposeUnit_adjoint, ← transposeUnit_mul]
    have h : C.adjoint.units (C.matrixUnit g) * C.matrixUnit g =
        AlgebraInvolution.scalarUnits (C.multiplier g) := by
      calc
        _ = (C.matrixUnit g)⁻¹ * (C.matrixUnit g * C.adjoint.units (C.matrixUnit g)) *
            C.matrixUnit g := by group
        _ = AlgebraInvolution.scalarUnits (C.multiplier g) := by
          rw [C.matrixUnit_similitude, ←
            ((AlgebraInvolution.scalarUnits_commute (C.multiplier g) (C.matrixUnit g)⁻¹).eq),
            mul_assoc, inv_mul_cancel, mul_one]
    rw [h, transposeUnit_scalar])

private theorem transposeSimilitude_inv (g : C.G) :
    transposeSimilitude C g⁻¹ = (transposeSimilitude C g)⁻¹ := by
  apply C.similitude_ext
  · simp only [transposeSimilitude, C.matrixUnit_ofSimilitude, map_inv]
    rfl
  · simp [transposeSimilitude]

private theorem transposeSimilitude_transposeSimilitude (g : C.G) :
    transposeSimilitude C (transposeSimilitude C g) = g := by
  apply C.similitude_ext
  · apply Units.ext
    rfl
  · rfl

private def leviTransposeInvFun (P : StandardLeviShape C.unitary) (g : C.standardLevi P) :
    C.standardLevi P :=
  ⟨transposeSimilitude C g.val⁻¹, (C.mem_standardLevi_iff_entry P _).mpr fun w i j hij =>
      (C.mem_standardLevi_iff_entry P g.val⁻¹).mp
        ((C.standardLevi P).inv_mem g.property) w j i hij.symm⟩

end Transpose

section Topology

variable {S : Type*} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [T2Space S]
  {n : ℕ} [NeZero n] (C : SimilitudeModel S n) (P : StandardLeviShape C.unitary)

private theorem continuous_transposeSimilitude : Continuous (transposeSimilitude C) := by
  apply C.isClosedEmbedding_matrixUnit.isEmbedding.continuous_iff.mpr
  apply Units.continuous_iff.mpr
  have hp (w : C.unitary.W) (i j : Fin n) : Continuous (fun x : C.unitary.R => x w j i) :=
    (continuous_apply_apply j i).comp (continuous_apply w)
  constructor
  · refine continuous_pi fun w => continuous_pi fun i => continuous_pi fun j => ?_
    change Continuous (fun g : C.G => (C.matrixUnit g).val w j i)
    exact (hp w i j).comp (Units.continuous_val.comp C.continuous_matrixUnit)
  · refine continuous_pi fun w => continuous_pi fun i => continuous_pi fun j => ?_
    change Continuous (fun g : C.G => ((C.matrixUnit g)⁻¹).val w j i)
    exact (hp w i j).comp (Units.continuous_coe_inv.comp C.continuous_matrixUnit)

private def leviTransposeInv : C.standardLevi P ≃ₜ* C.standardLevi P where
  toFun := leviTransposeInvFun C P
  invFun := leviTransposeInvFun C P
  left_inv g := by
    apply Subtype.ext
    change transposeSimilitude C (transposeSimilitude C g.val⁻¹)⁻¹ = g.val
    rw [← transposeSimilitude_inv, inv_inv, transposeSimilitude_transposeSimilitude]
  right_inv g := by
    apply Subtype.ext
    change transposeSimilitude C (transposeSimilitude C g.val⁻¹)⁻¹ = g.val
    rw [← transposeSimilitude_inv, inv_inv, transposeSimilitude_transposeSimilitude]
  map_mul' g h := by
    apply Subtype.ext
    apply C.matrixUnit_injective
    change C.matrixUnit (transposeSimilitude C (g.val * h.val)⁻¹) =
      C.matrixUnit (transposeSimilitude C g.val⁻¹ * transposeSimilitude C h.val⁻¹)
    rw [mul_inv_rev, map_mul]
    simp only [transposeSimilitude, C.matrixUnit_ofSimilitude, map_mul, transposeUnit_mul]
  continuous_toFun := ((continuous_transposeSimilitude C).comp continuous_subtype_val.inv).subtype_mk _
  continuous_invFun := ((continuous_transposeSimilitude C).comp continuous_subtype_val.inv).subtype_mk _

private theorem leviTransposeInv_torus {g : C.standardLevi P} (hg : g.val ∈ C.T) :
    leviTransposeInv C P g = g⁻¹ := by
  apply Subtype.ext
  apply C.matrixUnit_injective
  apply Units.ext
  funext w i j
  change (C.matrixUnit g.val⁻¹).val w j i = (C.matrixUnit g.val⁻¹).val w i j
  have hd := (C.mem_T_iff _).mp (C.T.inv_mem hg)
  by_cases hij : i = j
  · subst j
    rfl
  · exact (congrFun (hd (Ne.symm hij)) w).trans (congrFun (hd hij) w).symm

private theorem leviModularCharacter_eq_one (h2 : IsUnit (2 : S)) (g : C.standardLevi P) :
    modularCharacter g = 1 := by
  let B := (C.standardLeviPrincipalSeriesBorel P).borel
  obtain ⟨k, hk, hkP, hgk⟩ := C.exists_mul_mem_B_of_mem_standardLevi P g.property
  let l : C.standardLevi P := ⟨k, hkP⟩
  have hl : modularCharacter l = 1 :=
    Langlands.Haar.modularCharacter_eq_one_of_mem_compactOpen
      (C.leviLevel P).openSubgroup (C.leviLevel P).isCompact hk
  have hB : g * l ∈ (B.M : Set (C.standardLevi P)) * (B.U : Set (C.standardLevi P)) := by
    rw [← B.product_eq]
    exact hgk
  obtain ⟨t, ht, v, hv, he⟩ := hB
  have ht1 : modularCharacter t = 1 := by
    have hi := Aubert.General.modularCharacter_continuousMulEquiv (leviTransposeInv C P) t
    rw [leviTransposeInv_torus C P ht] at hi
    have hs : modularCharacter t ^ 2 = 1 := calc
      _ = modularCharacter t⁻¹ * modularCharacter t := by rw [hi, sq]
      _ = 1 := by rw [← map_mul, inv_mul_cancel, map_one]
    exact (pow_eq_one_iff_of_nonneg zero_le two_ne_zero).mp hs
  have hv1 : modularCharacter v = 1 := by
    let vU : B.U := ⟨v, hv⟩
    obtain ⟨K, hK, hmem⟩ :=
      C.standardLeviPrincipalSeriesBorel_isLimitOfCompactSubgroups h2 P {vU} isCompact_singleton
    exact Langlands.Haar.modularCharacter_eq_one_of_mem_compact (K.map B.U.subtype)
      (hK.image continuous_subtype_val) ⟨vU, hmem (Set.mem_singleton vU), rfl⟩
  have hm : modularCharacter (g * l) = 1 := by rw [← he, map_mul, ht1, hv1, mul_one]
  rwa [map_mul, hl, mul_one] at hm

private theorem leviHaar_isMulRightInvariant (h2 : IsUnit (2 : S)) :
    letI : MeasurableSpace C.G := C.borelMeasurableSpace
    (C.leviHaar P).IsMulRightInvariant := by
  let : MeasurableSpace C.G := C.borelMeasurableSpace
  let : BorelSpace C.G := C.borelSpace
  let : (C.leviHaar P).IsHaarMeasure := by unfold leviHaar volumeOneHaar; infer_instance
  let : (C.leviHaar P).Regular := by unfold leviHaar volumeOneHaar; infer_instance
  exact Langlands.Haar.isMulRightInvariant_of_modularCharacter_eq_one
    (leviModularCharacter_eq_one C P h2) _

end Topology

end SimilitudeModel

universe u v z w a b r

/-- Both corresponding standard Levi subgroups have two-sided volume-one Haar measure. -/
theorem unramifiedSimilitudeStandardLeviHaarUnimodular
    {F : Type r} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
    (E : UnramifiedSimilitudeDatum.{u, v, z, w, a, b} F n) :
    UnramifiedSimilitudeStandardLeviHaarUnimodular E := by
  intro P
  have h2 : IsUnit (2 : F) := isUnit_iff_ne_zero.mpr two_ne_zero
  have h2L : IsUnit (2 : E.extension.L) := by
    rw [← map_ofNat (algebraMap F E.extension.L) 2]
    exact h2.map _
  exact ⟨E.base.leviHaar_isMulRightInvariant P h2,
    E.upper.leviHaar_isMulRightInvariant (E.upperLeviShape P) h2L⟩

end Langlands.BaseChange.Unitary
