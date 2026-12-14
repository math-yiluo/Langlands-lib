import Langlands.BaseChange.Unitary.MultiplierFibre
import Langlands.BaseChange.Unitary.UnramifiedFieldOrbit
import Langlands.BaseChange.Unitary.SimilitudeRegularClassDescription.AdjointFactors

/-! # Local field orbits attached to multiplier factors -/

set_option autoImplicit false
set_option maxHeartbeats 800000
noncomputable section

universe r s u v a b
namespace Langlands.BaseChange.Unitary.MultiplierPresentation

open LocalField

variable {F : Type r} [Field F] [CharZero F] [TopologicalSpace F]
  [ValuativeRel F] [IsNonarchimedeanLocalField F]
  {S : Type s} [CommRing S] [TopologicalSpace S] {n : ℕ}
  (D : MultiplierPresentation.{r,s,a,b} F S) (C : SimilitudeModel.{u,v} S n)
  [DecidableEq D.P.I]

namespace Fibre

variable {D C} {i : D.P.I} (w : D.Fibre C i)

def conjugation : UnramifiedMap (C.unitary.B w.bar.val) (C.unitary.B w.val) where
  hom := (C.unitary.c w.val).toRingHom
  valuation_eq := normalizedMultiplicativeValuation_map (C.unitary.c w.val)
    (C.unitary.continuous_c w.val) (C.unitary.continuous_c_symm w.val)

theorem moved : ∃ x : ∀ v : D.Fibre C i, C.unitary.B v.val,
    x w ≠ w.conjugation.hom (x w.bar) := by
  classical
  by_cases h : C.unitary.bar w.val = w.val
  · obtain ⟨b,hb⟩ := C.unitary.exists_fixedConj_ne w.val h
    let y : C.M := Pi.single w.val b
    refine ⟨fun v => y v.val, ?_⟩
    change y w.val ≠ C.unitary.coefficientConjugation y w.val
    rw [C.unitary.coefficientConjugation_apply_of_fixed y w.val h]
    simpa [y] using hb.symm
  · refine ⟨Pi.single w 1, ?_⟩
    rw [Pi.single_eq_same, Pi.single_eq_of_ne (show w.bar ≠ w from fun e => h (congrArg Subtype.val e)),
      map_zero]
    exact one_ne_zero

end Fibre

/-- Copies of the three layers of fields in a common universe. -/
structure Copies where
  ground : Copy.{r,max s u v a b} F
  multiplier : ∀ i, Copy.{b,max s u v a b} (D.P.B i)
  coeff : ∀ w, Copy.{v,max s u v a b} (C.unitary.B w)

/-- An embedding into any one multiplier field bounds the size of the ground field. -/
def copies : Copies D C := by
  let j := Classical.arbitrary D.P.I
  let _ : Small.{max s u v a b} F := small_of_injective (algebraMap F (D.P.B j)).injective
  exact ⟨Copy.small F,fun _ => Copy.small _,fun _ => Copy.small _⟩

namespace Copies

variable {D C} (X : Copies D C)

abbrev Index (D : MultiplierPresentation.{r,s,a,b} F S) (C : SimilitudeModel.{u,v} S n)
    [DecidableEq D.P.I] (i : D.P.I) := ULift.{max s u v a b} (D.Fibre C i)

/-- The multiplier and coefficient fields on one orbit, with the original conjugation
transported to the common universe. -/
def fieldOrbit (i : D.P.I) : UnramifiedFieldOrbit X.ground.K := by
  classical
  let j := Classical.arbitrary (D.Fibre C i)
  let W := Index D C i
  let Z := fun w : W => X.coeff w.down.val
  let Y := X.multiplier i
  let τ : W → W := fun w => ⟨w.down.bar⟩
  let c := fun w : W => w.down.conjugation.transport (Z (τ w)) (Z w)
  let m := fun w : W => w.down.embedding.transport Y (Z w)
  have he (w : W) (x : (Z (τ w)).K) :
      (Z w).equiv ((c w).hom x) = w.down.conjugation.hom ((Z (τ w)).equiv x) :=
    (Z w).equiv.apply_symm_apply _
  have hm (w : W) (x : Y.K) : (Z w).equiv ((m w).hom x) = w.down.embedding.hom (Y.equiv x) :=
    (Z w).equiv.apply_symm_apply _
  refine { L := Y.K, base := (D.baseMap i).transport X.ground Y
           W := W, index := Fintype.ofFinite W, E := fun w => (Z w).K
           scalar := m, bar := τ, c := c, i := ⟨j⟩
           commutes := ?_, involutive := ?_, fixed := ?_, orbit := ?_, moved := ?_ }
  · intro w x
    apply (Z w).equiv.injective
    rw [he,hm,hm]
    exact w.down.conj_scalar _
  · intro x w
    apply (Z w).equiv.injective
    rw [he,he]
    exact Fibre.conj_involutive (fun v : D.Fibre C i => (X.coeff v.val).equiv (x ⟨v⟩)) w.down
  · intro x hx
    have h (w : W) : w.down.conjugation.hom ((Z (τ w)).equiv (x (τ w))) = (Z w).equiv (x w) := by
      rw [← he,hx]
    obtain ⟨t,ht⟩ := Fibre.fixed (fun v : D.Fibre C i => (X.coeff v.val).equiv (x ⟨v⟩)) (fun v => h ⟨v⟩)
    refine ⟨Y.equiv.symm t,fun w => (Z w).equiv.injective ?_⟩
    rw [hm, RingEquiv.apply_symm_apply]
    exact ht w.down
  · intro w
    exact (j.eq_or_bar w.down).imp (fun h => ULift.ext h) (fun h => ULift.ext h)
  · obtain ⟨x,hx⟩ := j.moved
    refine ⟨fun w => (Z w).equiv.symm (x w.down),fun h => hx ?_⟩
    have heq := congrArg (Z ⟨j⟩).equiv h
    rwa [RingEquiv.apply_symm_apply, he, RingEquiv.apply_symm_apply] at heq

end Copies
end Langlands.BaseChange.Unitary.MultiplierPresentation
