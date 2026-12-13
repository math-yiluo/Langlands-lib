import Langlands.Algebra.AdelicRegularUnitConjugacyProof
import Langlands.Algebra.CentralSimple.FiniteGaloisSplitting
import Langlands.BaseChange.Unitary.SimilitudeTwistedGramWitness
import Langlands.Shimura.Unitary.HarrisClozelSignPlaceComplement
import Mathlib.RingTheory.SimpleRing.Field

/-! # Patching algebra conjugators for an extended unit -/

noncomputable section

open NumberField
open Langlands.CentralSimple Langlands.Global Langlands.Shimura
open Langlands.GroupScheme.TensorGaloisPoint
open scoped TensorProduct

namespace Langlands.BaseChange.Unitary.SimilitudeTorus

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

variable {k A : Type} [Field k] [NumberField k] [Ring A] [Algebra k A]

set_option maxHeartbeats 800000 in
private theorem isConj_over_center (E : Type) [Field E] [NumberField E]
    [Algebra k E] [Algebra E A] [IsScalarTower k E A] [FiniteDimensional E A]
    [IsSimpleRing A] [Algebra.IsCentral E A] [IsDomain A]
    (a : Aˣ) (z : (Adeles k ⊗[k] A)ˣ)
    (hc : ∀ b c : A, Commute a.val b → Commute a.val c → Commute b c)
    (hl : ∀ v : Place k, IsConj (coefficientUnits (adeleProjection k v) (extendUnit (Adeles k) a))
      (coefficientUnits (adeleProjection k v) z)) :
    IsConj (extendUnit (Adeles k) a) z := by
  let S := finiteGaloisSplittingField E A
  let : NumberField S := NumberField.of_module_finite E S
  let : Algebra k (Adeles E) := ((algebraMap E (Adeles E)).comp (algebraMap k E)).toAlgebra
  let : IsScalarTower k E (Adeles E) := IsScalarTower.of_algebraMap_eq' rfl
  let j := HarrisClozel.divisionTensorAdelesEquiv k E A
  let J := Units.mapEquiv j.toRingEquiv.toMulEquiv
  have hj : J (extendUnit (Adeles k) a) = extendUnit (Adeles E) a := by
    apply Units.ext
    change j ((1 : Adeles k) ⊗ₜ[k] a.val) = (1 : Adeles E) ⊗ₜ[E] a.val
    rw [HarrisClozel.divisionTensorAdelesEquiv_tmul, map_one]
  have hconj : IsConj (extendUnit (Adeles E) a) (J z) := by
    refine adelicRegularUnitConjugacy E A S _ (finiteGaloisSplittingChart E A) a (J z)
      (minpoly E a.val) ?_ (minpoly.aeval _ _) hc ?_
    · exact (minpoly.irreducible (Algebra.IsIntegral.isIntegral (R := E) a.val)).separable
    intro p
    let q := restrictPlace k E p
    let v := HarrisClozel.divisionPlaceTensorMap (E := k) (A := A) p
    have hproj (u : (Adeles k ⊗[k] A)ˣ) :
        Units.map (AlgebraInvolution.changeCoefficients (A := A)
          (adeleProjection E p)).toMonoidHom (J u) =
        Units.map v.toMonoidHom (coefficientUnits (adeleProjection k q) u) :=
      Units.ext (HarrisClozel.divisionTensorAdelesEquiv_place p u.val)
    dsimp only
    rw [← hj, hproj, hproj]
    exact (Units.map v.toMonoidHom).map_isConj (hl q)
  rw [← hj] at hconj
  simpa only [MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] using
    J.symm.toMonoidHom.map_isConj hconj

set_option backward.isDefEq.respectTransparency.types false in
set_option maxHeartbeats 600000 in
private theorem isConj_of_division [FiniteDimensional k A] [IsSimpleRing A] [IsDomain A]
    (a : Aˣ) (z : (Adeles k ⊗[k] A)ˣ)
    (hc : ∀ b c : A, Commute a.val b → Commute a.val c → Commute b c)
    (hl : ∀ v : Place k, IsConj (coefficientUnits (adeleProjection k v) (extendUnit (Adeles k) a))
      (coefficientUnits (adeleProjection k v) z)) :
    IsConj (extendUnit (Adeles k) a) z := by
  let E : Type := Subalgebra.center k A
  have hE : IsField (Subalgebra.center k A) := IsSimpleRing.isField_center A
  let : Field E := hE.toField
  let : Algebra k E := inferInstanceAs (Algebra k (Subalgebra.center k A))
  have : FiniteDimensional k E := inferInstanceAs (FiniteDimensional k (Subalgebra.center k A))
  let : Algebra E A := (Subalgebra.center k A).val.toRingHom.toAlgebra' (fun x y =>
    (Subalgebra.mem_center_iff.mp x.property y).symm)
  have ht : IsScalarTower k E A := IsScalarTower.of_algebraMap_eq fun _ => rfl
  have hcentral : Algebra.IsCentral E A := ⟨fun x hx => Algebra.mem_bot.mpr ⟨⟨x, hx⟩, rfl⟩⟩
  have hfin : FiniteDimensional E A := Module.Finite.of_restrictScalars_finite k E A
  let : NumberField E := NumberField.of_module_finite k E
  exact @isConj_over_center k A _ _ _ _ E _ _ _ _ ht hfin _ hcentral _ a z hc hl

variable {L B R S : Type} [Field L] [Algebra k L] [Ring B] [Algebra k B]
  [CommRing R] [Algebra k R] [CommRing S] [Algebra k S]

/-- Put the coefficient ring first so that the extended algebra is constant. -/
def reorderAlgebra (k L B R : Type) [Field k] [Field L] [Algebra k L] [Ring B] [Algebra k B]
    [CommRing R] [Algebra k R] : (L ⊗[k] R) ⊗[k] B ≃ₐ[k] R ⊗[k] (L ⊗[k] B) :=
  (Algebra.TensorProduct.assoc k k k L R B).trans (Algebra.TensorProduct.leftComm k L R B)

abbrev reorderUnits (k L B R : Type) [Field k] [Field L] [Algebra k L] [Ring B] [Algebra k B]
    [CommRing R] [Algebra k R] :=
  Units.mapEquiv (reorderAlgebra k L B R).toRingEquiv.toMulEquiv

omit [NumberField k] in
theorem reorderUnits_naturality (f : R →ₐ[k] S) (x : ((L ⊗[k] R) ⊗[k] B)ˣ) :
    coefficientUnits f (reorderUnits k L B R x) =
      reorderUnits k L B S (coefficientUnits (tensorMap k L f) x) := by
  have h : (AlgebraInvolution.changeCoefficients f).comp (reorderAlgebra k L B R).toAlgHom =
      (reorderAlgebra k L B S).toAlgHom.comp
        (AlgebraInvolution.changeCoefficients (tensorMap k L f)) := by
    apply Algebra.TensorProduct.ext'
    intro u b
    induction u using TensorProduct.inductionOn with
    | tmul a r => rfl
    | add a c ha hc => rw [TensorProduct.add_tmul, map_add, map_add, ha, hc]
  exact Units.ext (DFunLike.congr_fun h x.val)

omit [NumberField k] in
theorem reorderUnits_extendUnit (a : Bˣ) :
    reorderUnits k L B R (extendUnit (L ⊗[k] R) a) = extendUnit R (extendUnit L a) :=
  Units.ext rfl

variable {P : Type} [Field P]
  [Algebra k P]
  {s : AlgebraInvolution k B} {g : s.similitudes}
  (e : P ≃ₐ[k] s.similitudeCentralizerAlgebra g)

include e in
omit [NumberField k] in
private theorem commutant_extended [Nontrivial B]
    (hd : ∀ x : L ⊗[k] B, x ≠ 0 → IsUnit x) (b c : L ⊗[k] B)
    (hb : Commute (extendUnit L (s.underlyingUnit g)).val b)
    (hc : Commute (extendUnit L (s.underlyingUnit g)).val c) : Commute b c := by
  by_cases hb0 : b = 0
  · simp [hb0, Commute, SemiconjBy]
  by_cases hc0 : c = 0
  · simp [hc0, Commute, SemiconjBy]
  obtain ⟨u, rfl⟩ := hd b hb0
  obtain ⟨v, rfl⟩ := hd c hc0
  let E := gramCentralizerUnits (K := k) (R := L) e
  let U : Subgroup.centralizer ({extendUnit L (s.underlyingUnit g)} : Set (L ⊗[k] B)ˣ) :=
    ⟨u, Subgroup.mem_centralizer_singleton_iff.mpr (Units.ext hb.eq.symm)⟩
  let V : Subgroup.centralizer ({extendUnit L (s.underlyingUnit g)} : Set (L ⊗[k] B)ˣ) :=
    ⟨v, Subgroup.mem_centralizer_singleton_iff.mpr (Units.ext hc.eq.symm)⟩
  have huv := (Commute.all (E.symm U) (E.symm V)).map E
  rw [E.apply_symm_apply, E.apply_symm_apply] at huv
  exact congrArg (fun x => x.val.val) huv.eq

include e in
set_option maxHeartbeats 800000 in
theorem isConj_extended_of_local [FiniteDimensional k B] [FiniteDimensional k L] [Nontrivial B]
    (hd : ∀ x : L ⊗[k] B, x ≠ 0 → IsUnit x) (z : ((L ⊗[k] Adeles k) ⊗[k] B)ˣ)
    (hl : ∀ v : Place k, let f := tensorMap k L (adeleProjection k v)
      IsConj (coefficientUnits f (extendUnit (L ⊗[k] Adeles k) (s.underlyingUnit g)))
        (coefficientUnits f z)) :
    IsConj (extendUnit (L ⊗[k] Adeles k) (s.underlyingUnit g)) z := by
  let : DivisionRing (L ⊗[k] B) := DivisionRing.ofIsUnitOrEqZero fun x =>
    (eq_or_ne x 0).elim Or.inr fun hx => Or.inl (hd x hx)
  let E := reorderUnits k L B (Adeles k)
  have h : IsConj (E (extendUnit (L ⊗[k] Adeles k) (s.underlyingUnit g))) (E z) := by
    rw [reorderUnits_extendUnit]
    apply isConj_of_division _ _ (commutant_extended e hd)
    intro v
    dsimp only [E]
    rw [← reorderUnits_extendUnit, reorderUnits_naturality, reorderUnits_naturality]
    exact (reorderUnits k L B _).toMonoidHom.map_isConj (hl v)
  simpa only [MulEquiv.coe_toMonoidHom, MulEquiv.symm_apply_apply] using
    E.symm.toMonoidHom.map_isConj h

end Langlands.BaseChange.Unitary.SimilitudeTorus
