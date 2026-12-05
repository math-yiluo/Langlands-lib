import Langlands.Shimura.PEL.HarrisCenterAdeleFactor
import Langlands.Shimura.PEL.HarrisFormOdd
import Langlands.Shimura.PEL.HarrisFormArithmeticTransport
import Langlands.ClassFieldTheory.Global.CyclicHasseNormProof
import Mathlib.Algebra.Algebra.Shrink
import Mathlib.Algebra.Field.Shrink
import Mathlib.RingTheory.Finiteness.Small
import Mathlib.RingTheory.SimpleRing.Congr

/-! # Finiteness and parity of the locally standard Harris form classes -/

noncomputable section

open NumberField _root_.Algebra
open scoped NumberField

namespace Langlands.Shimura.PEL

open Global Global.AdelicFunctoriality Langlands.ClassFieldTheory.Global

section SmallArithmetic

variable {E F A : Type}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F] [IsScalarTower ℚ E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ F A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

local notation "center" => HarrisLocallyStandardCenter (E := E) (F := F)
local notation "classes" => HarrisRegularFormClasses D
local notation "classOfCentral" =>
  (LocallyStandardRegularForm.classOf D.rationalInvolution ∘ harrisCentralForm D)

/-- In odd degree an injection from the actual form class set into the
finite quotient of integral ideles by the local power-residue kernel. -/
def harrisFormClassResidue (hn : Odd n) :
    classes → (integralIdeles E) ⧸ (localPowerResidue
      (placeAbove F (K := E)) (infinitePlaceAbove F (K := E))).ker :=
  fun c => QuotientGroup.mk
    (harrisCenterIntegralFactor ((harrisCentralForm_surjective_of_odd D hn c).choose)).integral

private theorem harrisCenter_relation_of_residue_eq (a b : center)
    (heq : (localPowerResidue (placeAbove F (K := E)) (infinitePlaceAbove F (K := E)))
        (harrisCenterIntegralFactor a).integral =
      (localPowerResidue (placeAbove F (K := E)) (infinitePlaceAbove F (K := E)))
        (harrisCenterIntegralFactor b).integral) :
    ∃ (c : ℚˣ) (z : Fˣ), 0 < (c : ℚ) ∧
      (a.val : E) = (b.val : E) * algebraMap ℚ E (c : ℚ) * Algebra.norm E (z : F) := by
  let A₀ := harrisCenterIntegralFactor a
  let B₀ := harrisCenterIntegralFactor b
  let W := placeAbove F (K := E)
  let U := infinitePlaceAbove F (K := E)
  let P := localPowerResidue W U
  let r : ℚˣ := A₀.rational / B₀.rational
  let j := Units.map (algebraMap ℚ E).toMonoidHom
  let t : Eˣ := a.val / (b.val * j r)
  have hr : 0 < (r : ℚ) := by
    simp only [r, Units.val_div_eq_div_val]
    exact div_pos A₀.positive B₀.positive
  have hP : P (A₀.integral / B₀.integral) = 1 := by rw [map_div]; exact div_eq_one.mpr heq
  obtain ⟨y, hy⟩ := mem_range_ideleNorm_of_localPowerResidue_eq_one W U _ hP
  let N := (ideleNorm (K := E) (L := F)).toMonoidHom
  let m := diagonalUnits E
  let δ : ℚˣ →* Ideles E := m.comp j
  have hN : N (A₀.preimage / B₀.preimage * y) = m t := by
    have ha := A₀.equation
    have hb := B₀.equation
    change m a.val = δ A₀.rational * (A₀.integral : Ideles E) * N A₀.preimage at ha
    change m b.val = δ B₀.rational * (B₀.integral : Ideles E) * N B₀.preimage at hb
    change N y = (A₀.integral : Ideles E) / (B₀.integral : Ideles E) at hy
    have hδ : m (j r) = δ A₀.rational / δ B₀.rational :=
      map_div δ A₀.rational B₀.rational
    simp only [t]
    rw [map_mul, map_div, hy, map_div, map_mul, hδ, ha, hb]
    apply Additive.ofMul.injective
    simp only [ofMul_mul, ofMul_div]
    abel
  let : IsCyclic (F ≃ₐ[E] F) := isCyclic_of_prime_card (p := 2)
    (by rw [IsGalois.card_aut_eq_finrank, Algebra.IsQuadraticExtension.finrank_eq_two])
  obtain ⟨z, hz⟩ := cyclicHasseNorm E F t (A₀.preimage / B₀.preimage * y) hN
  refine ⟨r, z, hr, ?_⟩
  change (a.val : E) =
    (b.val : E) * (j r : E) * (Units.map (Algebra.norm E : F →* E) z : E)
  rw [hz]
  exact congrArg Units.val (mul_div_cancel (b.val * j r) a.val).symm

theorem harrisFormClassResidue_injective (hn : Odd n) :
    Function.Injective (harrisFormClassResidue D hn) := by
  intro x y heq
  let a := (harrisCentralForm_surjective_of_odd D hn x).choose
  let b := (harrisCentralForm_surjective_of_odd D hn y).choose
  have ha : classOfCentral a = x := (harrisCentralForm_surjective_of_odd D hn x).choose_spec
  have hb : classOfCentral b = y := (harrisCentralForm_surjective_of_odd D hn y).choose_spec
  let P := localPowerResidue (placeAbove F (K := E)) (infinitePlaceAbove F (K := E))
  have hp : P ((harrisCenterIntegralFactor a).integral /
      (harrisCenterIntegralFactor b).integral) = 1 :=
    QuotientGroup.eq_iff_div_mem.mp heq
  rw [map_div] at hp
  replace hp : P (harrisCenterIntegralFactor a).integral =
      P (harrisCenterIntegralFactor b).integral := div_eq_one.mp hp
  rw [← ha, ← hb]
  exact (harrisCentralForm_class_eq_iff_of_odd D hn a b).mpr
    (harrisCenter_relation_of_residue_eq a b hp)

/-- Locally standard regular forms for the Harris involution have
finitely many positive rational classes, with the parity description
of `HarrisFormArithmeticStatement`. -/
private theorem harrisFormArithmetic_typeZero : HarrisFormArithmeticStatement D := by
  refine ⟨?_, harrisFormClasses_subsingleton_of_even D, fun hn => ?_⟩
  · rcases Nat.even_or_odd n with hn | hn
    · let := harrisFormClasses_subsingleton_of_even D hn
      infer_instance
    · let := localPowerResidue_ker_finiteIndex
        (placeAbove F (K := E)) (infinitePlaceAbove F (K := E))
      exact Finite.of_injective _ (harrisFormClassResidue_injective D hn)
  · exact ⟨harrisCentralForm D, harrisCentralForm_unit D, harrisCentralForm_surjective_of_odd D hn,
      harrisCentralForm_class_eq_iff_of_odd D hn⟩

end SmallArithmetic

variable {E F A : Type*}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F] [IsScalarTower ℚ E F]
  [Ring A] [Algebra E A] [Algebra F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)

set_option maxHeartbeats 600000 in
/-- Locally standard regular forms for the Harris involution have
finitely many positive rational classes, with the parity description
of `HarrisFormArithmeticStatement`. The arithmetic calculation on small
copies transfers along the equivalences to the original datum. -/
theorem harrisFormArithmetic [IsScalarTower E F A] : HarrisFormArithmeticStatement D := by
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
  exact harrisFormArithmetic_of_equiv D₀ D eE.toRingEquiv eF.toRingEquiv eA
    heF heA hσ (harrisFormArithmetic_typeZero D₀)

end Langlands.Shimura.PEL
