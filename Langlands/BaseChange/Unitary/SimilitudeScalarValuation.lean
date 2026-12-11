import Langlands.BaseChange.Unitary.SimilitudeMultiplierImage
import Langlands.BaseChange.Unitary.UnramifiedQuadraticNorm

/-! # Valuations of scalars at the quadratic factors of a similitude model

Let `C` be a similitude model over an unramified étale algebra `L = ∏_j L_j` of a local
field `F`. At a factor `B_w` of the coefficient algebra fixed by the index involution, the
fixed field `K_w` of the conjugation is the image of the scalars, and the scalar map
`L → B_w` factors through a single factor `L_j` as a homeomorphic isomorphism `L_j ≃ K_w`.
Since `L_j / F` and `B_w / K_w` are unramified, an element of `F` has the same normalized
valuation in `F` and in `B_w`. -/

noncomputable section

set_option autoImplicit false

open Topology
open scoped WithZero

namespace Langlands.BaseChange.Unitary

universe u v r a b

/-- Transport along an equality of indices is continuous for indexed topologies. -/
theorem continuous_ringEquiv_cast {ι : Type*} {R : ι → Type*} [∀ i, Mul (R i)] [∀ i, Add (R i)]
    [∀ i, TopologicalSpace (R i)] {i j : ι} (h : i = j) :
    Continuous (RingEquiv.cast h : R i ≃+* R j) := by
  subst h
  exact continuous_id

namespace UnramifiedUnitaryDatum

variable {n : ℕ} (D : UnramifiedUnitaryDatum.{u, v} n)

theorem continuous_fixedConj (w : D.W) (h : D.bar w = w) : Continuous (D.fixedConj w h) :=
  (D.continuous_c w).comp (continuous_ringEquiv_cast (R := D.B) h.symm)

theorem continuous_fixedConj_symm (w : D.W) (h : D.bar w = w) :
    Continuous (D.fixedConj w h).symm :=
  (continuous_ringEquiv_cast (R := D.B) h).comp (D.continuous_c_symm w)

/-- At a fixed index the coefficient conjugation is the fixed field automorphism. -/
theorem coefficientConjugation_apply_of_fixed (x : D.Coefficients) (w : D.W) (h : D.bar w = w) :
    D.coefficientConjugation x w = D.fixedConj w h (x w) := by
  change D.c w (x (D.bar w)) = D.c w (RingEquiv.cast h.symm (x w))
  rw [ringEquiv_cast_pi_apply]

end UnramifiedUnitaryDatum

namespace SimilitudeModel

variable {S : Type r} [CommRing S] [TopologicalSpace S] {n : ℕ}
  (C : SimilitudeModel.{u, v} S n)

/-- An element of the fixed field at a fixed index, extended by zero, is a scalar. -/
theorem exists_scalar_eq_single [DecidableEq C.unitary.W] (w : C.unitary.W)
    (h : C.unitary.bar w = w) (k : C.unitary.B w) (hk : C.unitary.fixedConj w h k = k) :
    ∃ s : S, C.scalar s = Pi.single w k := by
  obtain ⟨s, hs⟩ := (C.fixedCoefficients (Pi.single w k)).1 (by
    funext v
    by_cases hv : v = w
    · subst hv
      rw [C.unitary.coefficientConjugation_apply_of_fixed _ _ h, Pi.single_eq_same, hk]
    · have hbv : C.unitary.bar v ≠ w := by
        intro hb
        apply hv
        rw [← C.unitary.bar_involutive v, hb, h]
      change C.unitary.c v (Pi.single w k (C.unitary.bar v)) = Pi.single w k v
      rw [Pi.single_eq_of_ne hbv, Pi.single_eq_of_ne hv, map_zero])
  exact ⟨s, hs⟩

/-- Scalars are fixed by the conjugation at a fixed index. -/
theorem fixedConj_scalar (w : C.unitary.W) (h : C.unitary.bar w = w) (s : S) :
    C.unitary.fixedConj w h (C.scalar s w) = C.scalar s w := by
  rw [← C.unitary.coefficientConjugation_apply_of_fixed _ _ h, C.coefficientConjugation_scalar]

end SimilitudeModel

section Etale

variable {F : Type r} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {P : UnramifiedEtaleCoordinates.{a, b} F} {n : ℕ}
  (C : SimilitudeModel.{u, v} P.L n)

namespace SimilitudeModel

/-- The scalar map to a coefficient factor. -/
def scalarAt (w : C.unitary.W) : P.L →+* C.unitary.B w := (Pi.evalRingHom _ w).comp C.scalar

/-- The scalar map to a coefficient factor is supported on one factor of the scalars. -/
theorem exists_scalarAt_single_one (w : C.unitary.W) [DecidableEq P.I] :
    ∃ j : P.I, C.scalarAt w (Pi.single j 1) = 1 := by
  classical
  let _ : Fintype P.I := Fintype.ofFinite P.I
  by_contra hne
  push Not at hne
  have hid (j : P.I) : IsIdempotentElem (Pi.single j (1 : P.B j) : P.L) := by
    unfold IsIdempotentElem
    rw [← Pi.single_mul, mul_one]
  have h0 : ∀ j, C.scalarAt w (Pi.single j 1) = 0 := fun j =>
    (IsIdempotentElem.iff_eq_zero_or_one.mp ((hid j).map (C.scalarAt w))).resolve_right (hne j)
  have hsum : (1 : P.L) = ∑ j, Pi.single j (1 : P.B j) :=
    (Finset.univ_sum_single (1 : P.L)).symm
  have h1 := congrArg (C.scalarAt w) hsum
  rw [map_one, map_sum, Finset.sum_eq_zero fun j _ => h0 j] at h1
  exact one_ne_zero h1

variable (w : C.unitary.W) (j : P.I) [DecidableEq P.I]

/-- The scalar map restricted to one factor of the scalars. -/
def scalarFactor (hj : C.scalarAt w (Pi.single j 1) = 1) : P.B j →+* C.unitary.B w where
  toFun t := C.scalarAt w (Pi.single j t)
  map_one' := hj
  map_mul' s t := by rw [← map_mul, ← Pi.single_mul]
  map_zero' := by rw [Pi.single_zero, map_zero]
  map_add' s t := by rw [← map_add, ← Pi.single_add]

theorem scalarAt_eq_scalarFactor (hj : C.scalarAt w (Pi.single j 1) = 1) (x : P.L) :
    C.scalarAt w x = C.scalarFactor w j hj (x j) := by
  have hx : x * Pi.single j 1 = Pi.single j (x j) := by
    funext i
    by_cases hi : i = j
    · subst hi
      simp
    · simp [Pi.single_eq_of_ne hi]
  change C.scalarAt w x = C.scalarAt w (Pi.single j (x j))
  rw [← hx, map_mul, hj, mul_one]

end SimilitudeModel

/-- An element of `F` has the same normalized valuation at every fixed coefficient factor. -/
theorem SimilitudeModel.discreteValuation_scalar_algebraMap (w : C.unitary.W)
    (h : C.unitary.bar w = w) (x : F) :
    (C.unitary.localData w).discreteValuation (C.scalar (algebraMap F P.L x) w) =
      (LocalFieldData.ofInstances F).discreteValuation x := by
  classical
  obtain ⟨j, hj⟩ := C.exists_scalarAt_single_one w
  let c := C.unitary.fixedConj w h
  let K := fixedField c
  obtain ⟨h2, π, hπ⟩ := C.unitary.unramified w h
  have hc := C.unitary.continuous_fixedConj w h
  let T := fixedFieldLocalData c hc ⟨π, hπ⟩
  let _ : TopologicalSpace K := T.topology
  let _ : ValuativeRel K := T.valuativeRel
  let _ : IsNonarchimedeanLocalField K := T.localField
  have hemb : IsEmbedding (K.subtype : K → C.unitary.B w) :=
    fixedFieldLocalData_isEmbedding c hc ⟨π, hπ⟩
  let φ := C.scalarFactor w j hj
  have hφK (t : P.B j) : φ t ∈ K := C.fixedConj_scalar w h _
  let φK : P.B j →+* K := φ.codRestrict K hφK
  have hpre (k : K) : ∃ s : P.L, C.scalar s = Pi.single w (k : C.unitary.B w) :=
    C.exists_scalar_eq_single w h k k.property
  choose s hs using hpre
  have hφs (k : K) : φK (s k j) = k := by
    apply Subtype.ext
    change φ (s k j) = k
    rw [← C.scalarAt_eq_scalarFactor w j hj]
    change C.scalar (s k) w = k
    rw [hs, Pi.single_eq_same]
  have hinj : Function.Injective φK := φK.injective
  let ψ : P.B j ≃+* K := RingEquiv.ofBijective φK
    ⟨hinj, fun k => ⟨s k j, hφs k⟩⟩
  have hψ : Continuous ψ := by
    refine hemb.continuous_iff.mpr ?_
    change Continuous fun t : P.B j => C.scalar (Pi.single j t) w
    exact (continuous_apply w).comp (C.scalar_closedEmbedding.continuous.comp
      (continuous_single j))
  have hψs (k : K) : ψ.symm k = s k j := by
    apply ψ.injective
    rw [RingEquiv.apply_symm_apply]
    exact (hφs k).symm
  have hscont : Continuous s := by
    refine C.scalar_closedEmbedding.isEmbedding.continuous_iff.mpr ?_
    have : (C.scalar ∘ s) = fun k : K => Pi.single w (k : C.unitary.B w) := funext hs
    rw [this]
    exact (continuous_single w).comp hemb.continuous
  have hψ' : Continuous ψ.symm := by
    have : (ψ.symm : K → P.B j) = fun k => s k j := funext hψs
    rw [this]
    exact (continuous_apply j).comp hscont
  have hmap := LocalField.normalizedMultiplicativeValuation_map ψ hψ hψ'
    (algebraMap F (P.B j) x)
  have hK := congrArg (fun v : Valuation K ℤᵐ⁰ => v (ψ (algebraMap F (P.B j) x)))
    (fixedFieldLocalData_discreteValuation c hc ⟨π, hπ⟩)
  have hval : C.scalar (algebraMap F P.L x) w =
      ((ψ (algebraMap F (P.B j) x) : K) : C.unitary.B w) := by
    change C.scalarAt w (algebraMap F P.L x) = φ (algebraMap F (P.B j) x)
    rw [C.scalarAt_eq_scalarFactor w j hj]
    rfl
  rw [hval, ← P.unramified j x]
  exact hK.symm.trans hmap

end Etale

end Langlands.BaseChange.Unitary
