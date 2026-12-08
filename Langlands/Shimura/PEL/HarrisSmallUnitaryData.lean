import Langlands.Shimura.PEL.HarrisFormArithmeticTransport
import Langlands.Shimura.Unitary.DivisionCondition
import Mathlib.Algebra.Algebra.Shrink
import Mathlib.Algebra.Field.Shrink
import Mathlib.RingTheory.Finiteness.Small
import Mathlib.RingTheory.SimpleRing.Congr

/-! # Small presentations of Harris's unitary data -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shimura.PEL

open NumberField _root_.Algebra

variable {E F A : Type*}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

/-- A presentation of the CM tower and its algebra in `Type`, with equivalences
respecting the three algebra maps and the involution of the given datum. -/
structure HarrisSmallUnitaryData where
  (realField : Type)
  (cmField : Type)
  (algebra : Type)
  [fieldReal : Field realField]
  [fieldCM : Field cmField]
  [ringAlgebra : Ring algebra]
  [numberReal : NumberField realField]
  [numberCM : NumberField cmField]
  [totallyReal : IsTotallyReal realField]
  [totallyComplex : IsTotallyComplex cmField]
  [realCM : Algebra realField cmField]
  [realAlgebra : Algebra realField algebra]
  [cmAlgebra : Algebra cmField algebra]
  [ratAlgebra : Algebra ℚ algebra]
  [ratRealCM : IsScalarTower ℚ realField cmField]
  [ratRealAlgebra : IsScalarTower ℚ realField algebra]
  [ratCMAlgebra : IsScalarTower ℚ cmField algebra]
  [realCMAlgebra : IsScalarTower realField cmField algebra]
  [quadratic : IsQuadraticExtension realField cmField]
  datum : CentralSimpleUnitaryData realField cmField algebra n
  realEquiv : realField ≃ₐ[ℚ] E
  cmEquiv : cmField ≃ₐ[ℚ] F
  algebraEquiv : algebra ≃ₐ[ℚ] A
  map_realCM (x : realField) : cmEquiv (algebraMap realField cmField x) =
    algebraMap E F (realEquiv x)
  map_realAlgebra (x : realField) : algebraEquiv (algebraMap realField algebra x) =
    algebraMap E A (realEquiv x)
  map_cmAlgebra (x : cmField) : algebraEquiv (algebraMap cmField algebra x) =
    algebraMap F A (cmEquiv x)
  map_involution (a : algebra) : algebraEquiv (datum.involution a) = D.involution (algebraEquiv a)

attribute [instance] HarrisSmallUnitaryData.fieldReal HarrisSmallUnitaryData.fieldCM
  HarrisSmallUnitaryData.ringAlgebra HarrisSmallUnitaryData.numberReal HarrisSmallUnitaryData.numberCM
  HarrisSmallUnitaryData.totallyReal HarrisSmallUnitaryData.totallyComplex
  HarrisSmallUnitaryData.realCM HarrisSmallUnitaryData.realAlgebra HarrisSmallUnitaryData.cmAlgebra
  HarrisSmallUnitaryData.ratAlgebra HarrisSmallUnitaryData.ratRealCM
  HarrisSmallUnitaryData.ratRealAlgebra HarrisSmallUnitaryData.ratCMAlgebra
  HarrisSmallUnitaryData.realCMAlgebra HarrisSmallUnitaryData.quadratic

namespace HarrisSmallUnitaryData

set_option maxHeartbeats 600000 in
/-- Shrink the finite rational vector spaces of the unitary datum. -/
def ofFinite : HarrisSmallUnitaryData D := by
  let : IsScalarTower ℚ E F := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let : IsScalarTower ℚ F A := IsScalarTower.of_algebraMap_eq' (Subsingleton.elim _ _)
  let : Module.Finite F A := D.finite
  let : Module.Finite ℚ A := Module.Finite.trans F A
  let : Small.{0} E := Module.Finite.small ℚ E
  let : Small.{0} F := Module.Finite.small ℚ F
  let : Small.{0} A := Module.Finite.small ℚ A
  let E₀ : Type := Shrink.{0} E
  let F₀ : Type := Shrink.{0} F
  let A₀ : Type := Shrink.{0} A
  let eE : E₀ ≃ₐ[ℚ] E := Shrink.algEquiv ℚ E
  let eF : F₀ ≃ₐ[ℚ] F := Shrink.algEquiv ℚ F
  let eA : A₀ ≃ₐ[ℚ] A := Shrink.algEquiv ℚ A
  let : NumberField E₀ := NumberField.of_ringEquiv E E₀ eE.symm.toRingEquiv
  let : NumberField F₀ := NumberField.of_ringEquiv F F₀ eF.symm.toRingEquiv
  let : IsTotallyReal E₀ := IsTotallyReal.ofRingEquiv eE.symm.toRingEquiv
  let : IsTotallyComplex F₀ := isTotallyComplex_of_algebra F F₀
  let : Algebra E₀ F₀ := Algebra.compHom F₀ eE.toRingHom
  let : Algebra E₀ A₀ := Algebra.compHom A₀ eE.toRingHom
  let : Algebra F₀ A₀ := Algebra.compHom A₀ eF.toRingHom
  have heF (a : E₀) : eF (algebraMap E₀ F₀ a) = algebraMap E F (eE a) :=
    (Shrink.algEquiv E F).commutes (eE a)
  have heA (a : E₀) : eA (algebraMap E₀ A₀ a) = algebraMap E A (eE a) :=
    (Shrink.algEquiv E A).commutes (eE a)
  have hfA (a : F₀) : eA (algebraMap F₀ A₀ a) = algebraMap F A (eF a) :=
    (Shrink.algEquiv F A).commutes (eF a)
  let : IsScalarTower ℚ E₀ F₀ := IsScalarTower.of_algebraMap_eq fun q => eF.injective <| by
    rw [eF.commutes, heF, eE.commutes, ← IsScalarTower.algebraMap_apply ℚ E F]
  let : IsScalarTower ℚ E₀ A₀ := IsScalarTower.of_algebraMap_eq fun q => eA.injective <| by
    rw [eA.commutes, heA, eE.commutes, ← IsScalarTower.algebraMap_apply ℚ E A]
  let : IsScalarTower ℚ F₀ A₀ := IsScalarTower.of_algebraMap_eq fun q => eA.injective <| by
    rw [eA.commutes, hfA, eF.commutes, ← IsScalarTower.algebraMap_apply ℚ F A]
  let : IsScalarTower E₀ F₀ A₀ := IsScalarTower.of_algebraMap_eq fun a => eA.injective <| by
    rw [heA, hfA, heF, ← IsScalarTower.algebraMap_apply E F A]
  let : IsQuadraticExtension E₀ F₀ :=
    { finrank_eq_two' :=
      (Algebra.finrank_eq_of_equiv_equiv eE.toRingEquiv eF.toRingEquiv
        (RingHom.ext fun a => (heF a).symm)).trans
        (IsQuadraticExtension.finrank_eq_two E F) }
  have hsmul (r : E₀) (a : A₀) : eA (r • a) = eE r • eA a := by
    simp only [Algebra.smul_def, map_mul, heA]
  let σ₀ : AlgebraInvolution E₀ A₀ :=
    { linear :=
      { toFun := fun a => eA.symm (D.involution (eA a))
        map_add' := by simp
        map_smul' := fun r a => eA.injective <| by
          change eA (eA.symm (D.involution (eA (r • a)))) =
            eA (r • eA.symm (D.involution (eA a)))
          rw [eA.apply_symm_apply, hsmul, hsmul, eA.apply_symm_apply,
            D.involution.apply_smul] }
      map_one := by
        change eA.symm (D.involution (eA 1)) = 1
        simp
      map_mul a b := by
        change eA.symm (D.involution (eA (a * b))) =
          eA.symm (D.involution (eA b)) * eA.symm (D.involution (eA a))
        simp
      involutive a := by
        change eA.symm (D.involution (eA (eA.symm (D.involution (eA a))))) = a
        simp }
  have hσ (a : A₀) : eA (σ₀ a) = D.involution (eA a) := eA.apply_symm_apply _
  have hrank : Module.finrank F₀ A₀ = n ^ 2 :=
    (Algebra.finrank_eq_of_equiv_equiv eF.toRingEquiv eA.toRingEquiv
      (RingHom.ext fun a => (hfA a).symm)).trans D.dimension
  let D₀ : CentralSimpleUnitaryData E₀ F₀ A₀ n :=
    { involution := σ₀
      onCenter a := eA.injective <| by
        rw [hσ, hfA, hfA, D.onCenter]
        exact congrArg (algebraMap F A)
          (cmConjugation_comm_of_ringEquiv (E := E₀) (E' := E) eF.toRingEquiv a).symm
      rank_gt_one := D.rank_gt_one
      central := ⟨fun z hz => by
        have hz' : eA z ∈ Subalgebra.center F A :=
          (MulEquivClass.apply_mem_center_iff eA).2 hz
        obtain ⟨a, ha⟩ := Algebra.mem_bot.mp (D.central.out hz')
        exact Algebra.mem_bot.mpr ⟨eF.symm a, eA.injective (by rw [hfA, eF.apply_symm_apply, ha])⟩⟩
      simple := IsSimpleRing.of_ringEquiv eA.symm.toRingEquiv D.simple
      finite := Module.finite_of_finrank_pos (by
        rw [hrank]
        exact pow_pos (Nat.zero_lt_of_lt D.rank_gt_one) 2)
      dimension := hrank }
  exact
    { realField := E₀
      cmField := F₀
      algebra := A₀
      datum := D₀
      realEquiv := eE
      cmEquiv := eF
      algebraEquiv := eA
      map_realCM := heF
      map_realAlgebra := heA
      map_cmAlgebra := hfA
      map_involution := hσ }

variable {D} (S : HarrisSmallUnitaryData D)

omit [IsScalarTower E F A] [IsScalarTower ℚ E A] in
/-- The division condition holds on the small algebra exactly when it holds on the given algebra. -/
theorem isDivision_iff : S.datum.IsDivision ↔ D.IsDivision := by
  constructor
  · intro h a ha
    obtain ⟨b, rfl⟩ := S.algebraEquiv.surjective a
    exact (h b (fun hb => ha (hb ▸ map_zero S.algebraEquiv))).map S.algebraEquiv
  · intro h a ha
    have hu := h (S.algebraEquiv a) (fun hz => ha (S.algebraEquiv.injective (hz.trans
      (map_zero S.algebraEquiv).symm)))
    simpa only [AlgEquiv.symm_apply_apply] using hu.map S.algebraEquiv.symm

end HarrisSmallUnitaryData

end Langlands.Shimura.PEL
