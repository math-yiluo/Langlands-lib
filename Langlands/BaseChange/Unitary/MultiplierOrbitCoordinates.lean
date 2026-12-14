import Langlands.BaseChange.Unitary.OrbitLocalComparison
import Langlands.BaseChange.Unitary.MultiplierFieldOrbit
import Langlands.BaseChange.Unitary.FieldOrbitTensor
import Langlands.LocalField.SuppliedPadicExtension

/-! # Local orbit coordinates of an unramified similitude model -/

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 140000
noncomputable section

open scoped ValuativeRel TensorProduct
universe r s u v a b

namespace Langlands.BaseChange.Unitary.MultiplierPresentation.Copies

open LocalField

variable {F : Type r} [Field F] [CharZero F] [TopologicalSpace F]
  [ValuativeRel F] [IsNonarchimedeanLocalField F]
  {S : Type s} [CommRing S] [TopologicalSpace S] {n : ℕ}
  {D : MultiplierPresentation.{r,s,a,b} F S} {C : SimilitudeModel.{u,v} S n}
  [DecidableEq D.P.I] (X : Copies D C) (P : StandardLeviShape C.unitary)


/-- The family of integral orbits with the prescribed blocks. -/
def orbits (i : ULift.{max s u v a b} D.P.I) : IntegralBlockOrbit 𝒪[X.ground.K] n :=
  (X.fieldOrbit i.down).integral (fun w => P.blocks w.down.val)
    (fun w => P.reverseBlocks w.down.val)

/-- Return to the original coefficient indices, forgetting the fibre labels. -/
def indices : (Σ i, (X.orbits P i).W) ≃ C.unitary.W :=
  Equiv.trans (show (Σ i, (X.orbits P i).W) ≃ (Σ i, D.Fibre C i) from
    { toFun := fun j => ⟨j.1.down,j.2.down⟩
      invFun := fun j => ⟨⟨j.1⟩,⟨j.2⟩⟩
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl }) (D.fibreEquiv C)

/-- Tensor multiplier coordinates in the given product presentation. -/
def multipliers : (∀ i : ULift.{max s u v a b} D.P.I, (X.fieldOrbit i.down).Scalars) ≃+* D.P.L where
  toFun t j := (X.multiplier j).equiv ((X.fieldOrbit j).evalScalar (t ⟨j⟩))
  invFun t i := (X.fieldOrbit i.down).evalScalar.symm ((X.multiplier i.down).equiv.symm (t i.down))
  left_inv t := by funext i; simp only [RingEquiv.symm_apply_apply]
  right_inv t := by funext j; simp only [RingEquiv.apply_symm_apply]
  map_add' x y := by funext j; simp only [Pi.add_apply, map_add]
  map_mul' x y := by funext j; simp only [Pi.mul_apply, map_mul]

abbrev entry (i : ULift.{max s u v a b} D.P.I) (w : (X.fieldOrbit i.down).W) :=
  ((X.fieldOrbit i.down).evalEntry w).trans (X.coeff w.down.val).equiv

theorem entry_scalar (i : ULift.{max s u v a b} D.P.I) (w : (X.fieldOrbit i.down).W) (t : (X.fieldOrbit i.down).Scalars) :
    X.entry i w (t ⊗ₜ[(X.fieldOrbit i.down).R] (1 : (X.fieldOrbit i.down).B w)) =
      w.down.embedding.hom ((X.multiplier i.down).equiv ((X.fieldOrbit i.down).evalScalar t)) := by
  rw [entry,RingEquiv.trans_apply,UnramifiedFieldOrbit.evalEntry_scalar]
  exact (X.coeff w.down.val).equiv.apply_symm_apply _

theorem entry_conj (i : ULift.{max s u v a b} D.P.I) (w : (X.fieldOrbit i.down).W)
    (z : (X.fieldOrbit i.down).Entries ((X.fieldOrbit i.down).bar w)) :
    X.entry i w (baseChangePartnerConj (X.fieldOrbit i.down).bar
      (X.fieldOrbit i.down).integerConj (X.fieldOrbit i.down).Scalars w z) =
      C.unitary.c w.down.val (X.entry i ((X.fieldOrbit i.down).bar w) z) := by
  rw [entry,RingEquiv.trans_apply,UnramifiedFieldOrbit.evalEntry_conj]
  exact (X.coeff w.down.val).equiv.apply_symm_apply _

/-- The tensor algebra identifications preserve scalar and partner maps. -/
def coordinates : OrbitCoordinates (X.orbits P) X.ground.K C where
  index := X.indices P
  scalar := X.multipliers.trans D.equiv
  entry := X.entry
  scalar_entry t i w := (X.entry_scalar i w (t i)).trans (w.down.scalar (X.multipliers t)).symm
  conj_entry x i w := by
    refine (X.entry_conj i w ((X.entry i ((X.fieldOrbit i.down).bar w)).symm
      (x (C.unitary.bar w.down.val)))).trans ?_
    rw [RingEquiv.apply_symm_apply]
    rfl

private theorem integral_entry (i : ULift.{max s u v a b} D.P.I) (w : (X.fieldOrbit i.down).W)
    (z : (X.fieldOrbit i.down).Entries w) :
    (∃ t : (X.fieldOrbit i.down).B w,
      (1 : (X.fieldOrbit i.down).Scalars) ⊗ₜ[(X.fieldOrbit i.down).R] t = z) ↔
    X.entry i w z ∈ (C.unitary.localData w.down.val).Integers := by
  refine ((X.fieldOrbit i.down).entry_integral w z).trans ?_
  exact (mem_integers_map_iff_of_continuous (X.coeff w.down.val).equiv.toRingHom
    (X.coeff w.down.val).continuous ((X.fieldOrbit i.down).evalEntry w z)).symm

private theorem integral_scalar (i : ULift.{max s u v a b} D.P.I) (z : (X.fieldOrbit i.down).Scalars)
    (h : ∀ w : (X.fieldOrbit i.down).W, X.entry i w
      (z ⊗ₜ[(X.fieldOrbit i.down).R] (1 : (X.fieldOrbit i.down).B w)) ∈
        (C.unitary.localData w.down.val).Integers) :
    (X.fieldOrbit i.down).evalScalar z ∈ 𝒪[(X.fieldOrbit i.down).L] := by
  let H := X.fieldOrbit i.down
  have he := (H.entry_integral H.i _).mp ((X.integral_entry i H.i _).mpr (h H.i))
  rw [UnramifiedFieldOrbit.evalEntry_scalar] at he
  exact (mem_integers_map_iff_of_continuous (H.scalar H.i).hom
    (H.scalar H.i).continuous (H.evalScalar z)).mp he

/-- The tensor identifications give the required local topologies and integral tests. -/
def localComparison : (X.coordinates P).LocalComparison where
  topology i := (X.fieldOrbit i.down).scalarTopology
  topRing i := (X.fieldOrbit i.down).topologicalRing_scalars
  tmul i := (X.fieldOrbit i.down).continuous_tmul
  cont i w := by
    let _ := (X.fieldOrbit i.down).scalarTopology
    let _ := moduleTopology (X.fieldOrbit i.down).Scalars ((X.fieldOrbit i.down).Entries w)
    change Continuous ((X.coeff w.down.val).equiv ∘ (X.fieldOrbit i.down).evalEntry w)
    exact (X.coeff w.down.val).continuous.comp ((X.fieldOrbit i.down).continuous_evalEntry w)
  integral := X.integral_entry
  unit i z h h' := ((X.fieldOrbit i.down).scalar_integral z).mpr
    ⟨X.integral_scalar i _ h, X.integral_scalar i _ h'⟩

end Langlands.BaseChange.Unitary.MultiplierPresentation.Copies
