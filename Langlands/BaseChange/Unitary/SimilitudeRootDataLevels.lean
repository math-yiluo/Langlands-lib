import Langlands.BaseChange.Unitary.SimilitudeLeviRegularLevel
import Langlands.BaseChange.Unitary.SimilitudeSphericalSeparation

/-! # Elementary trace levels at regular points of matrix root data

For the Borel data `SimilitudeModel.principalSeriesBorel` and
`SimilitudeModel.standardLeviPrincipalSeriesBorel`, every regular torus point of a matrix
root datum has an elementary trace level (`SimilitudeModel.exists_elementaryTraceLevel` and
`SimilitudeModel.exists_elementaryTraceLevel_standardLevi`). This is the level hypothesis of
`PrincipalSeries.BorelData.elementaryTraceWeights_of`.

The bridge is `SimilitudeModel.isRegularFor_of_hasMatrixRootData`: at a regular torus point
of a matrix root datum, the diagonal valuations increase strictly along every positive entry.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary.SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] {r : ℕ} (C : SimilitudeModel S (r + 1))

/-- A diagonal similitude multiplies diagonal entries. -/
theorem component_mul_apply_self {x : C.G} (hx : x ∈ C.T) (y : C.G) (w : C.unitary.W)
    (i : Fin (r + 1)) :
    C.component w (x * y) i i = C.component w x i i * C.component w y i i := by
  rw [map_mul, Units.val_mul, Matrix.mul_apply, Finset.sum_eq_single i
    (fun l _ hl => by rw [(C.component_isDiag hx w) (Ne.symm hl), zero_mul])
    (fun h => absurd (Finset.mem_univ i) h)]

/-- The normalized discrete valuation of a coefficient factor orders elements as its
valuation does. -/
theorem discreteValuation_lt_iff (w : C.unitary.W) (x y : C.unitary.B w) :
    (C.unitary.localData w).discreteValuation x < (C.unitary.localData w).discreteValuation y ↔
      ValuativeRel.valuation (C.unitary.B w) x < ValuativeRel.valuation (C.unitary.B w) y :=
  map_lt_map_iff (IsNonarchimedeanLocalField.valueGroupWithZeroIsoInt (C.unitary.B w))

/-- A diagonal similitude has nonzero diagonal entries. -/
theorem component_apply_self_ne_zero {x : C.G} (hx : x ∈ C.T) (w : C.unitary.W)
    (i : Fin (r + 1)) : C.component w x i i ≠ 0 := by
  have h := C.component_mul_apply_self hx x⁻¹ w i
  rw [mul_inv_cancel, map_one, Units.val_one, Matrix.one_apply_eq] at h
  exact left_ne_zero_of_mul_eq_one h.symm

/-- If `E` is contained in `E'`, regularity for `E'` implies regularity for `E`. -/
theorem IsRegularFor.mono {E E' : C.unitary.W → Fin (r + 1) → Fin (r + 1) → Prop}
    (hEE' : ∀ w i j, E w i j → E' w i j) {t : C.G} (h : C.IsRegularFor E' t) :
    C.IsRegularFor E t := fun w i j hE hij => h w i j (hEE' w i j hE) hij

/-- The positions `(i, j)` of the coefficient factor `w` that lie in one block of the
standard Levi shape `P`; for `P = none` (the full group) every position. The positive
entries of `P` are the positions of this set with `i < j`
(`SimilitudeModel.isPositiveEntry_iff`). -/
def blockEntries (P : Option (StandardLeviShape C.unitary)) (w : C.unitary.W)
    (i j : Fin (r + 1)) : Prop :=
  ∀ shape ∈ P, (shape.blocks w).coordinateBlock i = (shape.blocks w).coordinateBlock j

theorem isPositiveEntry_iff (P : Option (StandardLeviShape C.unitary)) (w : C.unitary.W)
    (i j : Fin (r + 1)) : C.IsPositiveEntry P (w, i, j) ↔ i < j ∧ C.blockEntries P w i j :=
  Iff.rfl

theorem blockEntries_none (w : C.unitary.W) (i j : Fin (r + 1)) :
    C.blockEntries none w i j :=
  fun _ hs => absurd hs (Option.not_mem_none _)

theorem blockEntries_some (P : StandardLeviShape C.unitary) (w : C.unitary.W)
    (i j : Fin (r + 1)) : C.blockEntries (some P) w i j ↔ C.leviEntries P w i j := by
  refine ⟨fun h => h P rfl, fun h shape hs => ?_⟩
  rw [Option.mem_some_iff] at hs
  subst hs
  exact h

section RootData

variable [IsTopologicalRing S] [T2Space S]

open PrincipalSeries in
/-- At a regular torus point of a matrix root datum, the diagonal valuations strictly
increase along every positive entry. The point and the uniformizer section at its valuation
differ by the compact part of the torus, which has unit diagonal entries. -/
theorem isRegularFor_of_hasMatrixRootData {G : Type*} [Group G] [TopologicalSpace G]
    {B : BorelData G} {T : TorusCoordinates B} {R : RootData T}
    {inclusion : B.borel.M →* C.T} {P : Option (StandardLeviShape C.unitary)}
    (hR : C.HasMatrixRootData T R inclusion P)
    (hK : ∀ k : B.borel.M, (k : G) ∈ B.level.subgroup →
      ((inclusion k : C.T) : C.G) ∈ C.K.subgroup)
    {t : B.borel.M} (ht : IsRegularTorusPoint R t) :
    C.IsRegularFor (C.blockEntries P) ((inclusion t : C.T) : C.G) := by
  classical
  let _ : Fintype C.unitary.W := Fintype.ofFinite _
  intro w i j hE hij
  obtain ⟨degree, -, hroot, -, -⟩ := hR
  obtain ⟨k, hk⟩ := hroot (w, i, j) (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hij, hE⟩)
  set τ := (T.valuation t).toAdd with hτ
  have hpos : 0 < C.entryWeight T inclusion (w, i, j) τ := by
    have h0 := ht k
    change 0 < R.root k τ at h0
    rcases hk with hk | ⟨f, -, hk⟩
    · rwa [hk] at h0
    · rw [hk τ] at h0
      omega
  set a := T.atUniformizer τ with ha
  have hval : T.valuation (t⁻¹ * a) = 1 := by
    rw [map_mul, map_inv, ha, TorusCoordinates.atUniformizer, hτ, ofAdd_toAdd,
      T.valuation_uniformizer, inv_mul_cancel]
  have hkT : t⁻¹ * a ∈ B.torusLevel.subgroup := by
    rw [← T.ker_valuation]
    exact hval
  have hkK := hK _ (show ((t⁻¹ * a : B.borel.M) : G) ∈ B.level.subgroup from hkT)
  have hincl : ((inclusion a : C.T) : C.G) =
      ((inclusion t : C.T) : C.G) * ((inclusion (t⁻¹ * a) : C.T) : C.G) := by
    rw [← Subgroup.coe_mul, ← map_mul, mul_inv_cancel_left]
  have hv (l : Fin (r + 1)) :
      ValuativeRel.valuation (C.unitary.B w) (C.component w (inclusion a : C.G) l l) =
        ValuativeRel.valuation (C.unitary.B w) (C.component w (inclusion t : C.G) l l) := by
    rw [hincl, C.component_mul_apply_self (inclusion t).property, map_mul,
      valuation_diag_eq_one ((C.mem_principalLevel_iff 0 _).mp ((C.mem_K_iff_mem_principalLevel_zero _).mp hkK) w)
        (C.component_isDiag (inclusion (t⁻¹ * a)).property w) l, mul_one]
  rw [← hv i, ← hv j, ← C.discreteValuation_lt_iff]
  have hi := C.component_apply_self_ne_zero (inclusion a).property w i
  have hj := C.component_apply_self_ne_zero (inclusion a).property w j
  rw [← WithZero.log_lt_log ((map_ne_zero _).mpr hi) ((map_ne_zero _).mpr hj)]
  change 0 < -WithZero.log ((C.unitary.localData w).discreteValuation
      (C.component w (inclusion a : C.G) i i)) -
    -WithZero.log ((C.unitary.localData w).discreteValuation
      (C.component w (inclusion a : C.G) j j)) at hpos
  linarith

end RootData

section Levels

variable [IsTopologicalRing S] [T2Space S]

open PrincipalSeries in
/-- Every regular torus point of a matrix root datum of the similitude group has an
elementary trace level. -/
theorem exists_elementaryTraceLevel {T : TorusCoordinates C.principalSeriesBorel}
    {R : RootData T} (hR : C.HasMatrixRootData T R (MonoidHom.id C.T) none)
    (t : C.principalSeriesBorel.borel.M) (ht : IsRegularTorusPoint R t) :
    ∃ (J : Shimura.CompactOpenLevel C.G) (Nbar : Subgroup C.G),
      Jacquet.IsElementaryTraceLevel C.principalSeriesBorel.level J
        C.principalSeriesBorel.borel.U C.principalSeriesBorel.borel.M Nbar t 1 :=
  ⟨_, _, C.isElementaryTraceLevel_self t.property
    (IsRegularFor.mono C (fun w i j _ => C.blockEntries_none w i j)
      (C.isRegularFor_of_hasMatrixRootData hR (fun _ hk => hk) ht))⟩

set_option synthInstance.maxHeartbeats 200000 in
open PrincipalSeries in
/-- Every regular torus point of a matrix root datum of a standard Levi has an elementary
trace level in that Levi. -/
theorem exists_elementaryTraceLevel_standardLevi (P : StandardLeviShape C.unitary)
    {T : TorusCoordinates (C.standardLeviPrincipalSeriesBorel P)} {R : RootData T}
    (hR : C.HasMatrixRootData T R (C.standardLeviTorusInclusion P) (some P))
    (t : (C.standardLeviPrincipalSeriesBorel P).borel.M) (ht : IsRegularTorusPoint R t) :
    ∃ (J : Shimura.CompactOpenLevel (C.standardLevi P)) (Nbar : Subgroup (C.standardLevi P)),
      Jacquet.IsElementaryTraceLevel (C.standardLeviPrincipalSeriesBorel P).level J
        (C.standardLeviPrincipalSeriesBorel P).borel.U
        (C.standardLeviPrincipalSeriesBorel P).borel.M Nbar t 1 :=
  ⟨_, _, C.isElementaryTraceLevel_standardLevi P _ rfl t.property
    (IsRegularFor.mono C (fun w i j h => (C.blockEntries_some P w i j).mpr h)
      (C.isRegularFor_of_hasMatrixRootData hR (fun _ hk => hk) ht))⟩

end Levels

end Langlands.BaseChange.Unitary.SimilitudeModel
