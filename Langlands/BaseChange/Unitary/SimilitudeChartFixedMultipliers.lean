import Langlands.BaseChange.Unitary.SimilitudeChartNormUnits
import Langlands.BaseChange.Unitary.SimilitudeChartNormFibre
import Langlands.BaseChange.Unitary.SimilitudeMultiplierImage
import Langlands.BaseChange.CyclicAlgebraHilbert90

/-! # Fixed and unit multipliers of the chart products

See `SimilitudeChartFixedMultipliers.md`.
-/

noncomputable section

set_option autoImplicit false

open Langlands.Shimura Langlands.TraceFormula Langlands.HarmonicAnalysis

namespace Langlands.BaseChange.Unitary

/-- The normalized order of an integer power. -/
theorem localFieldData_ord_zpow {K : Type*} [Field K] (T : LocalFieldData K) (a : K) (z : ℤ) :
    T.ord (a ^ z) = z * T.ord a := by
  unfold LocalFieldData.ord
  rw [map_zpow₀, WithZero.log_zpow, smul_eq_mul, mul_neg]

/-- A ring homomorphism of nonarchimedean local fields preserves elements of valuation one. -/
theorem valuation_ringHom_eq_one {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] (g : K →+* L) {x : K}
    (hx : ValuativeRel.valuation K x = 1) : ValuativeRel.valuation L (g x) = 1 := by
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, map_zero] at hx
    exact zero_ne_one hx
  let u : Kˣ := Units.mk0 x hx0
  obtain ⟨h1, h2⟩ := (ord_eq_zero_iff_hasCompactPowers u).mp
    ((ofInstances_ord_eq_zero_iff hx0).mpr hx)
  have hc : Continuous g.toMonoidHom := LocalFieldRingHom.continuous_ringHom g
  let u' : Lˣ := Units.map g.toMonoidHom u
  have he : ((u'⁻¹ : Lˣ) : L) = g.toMonoidHom ((u⁻¹ : Kˣ) : K) := by
    rw [← map_inv]
    rfl
  have h := (ord_eq_zero_iff_hasCompactPowers u').mpr ⟨h1.map _ hc, by rw [he]; exact h2.map _ hc⟩
  exact (ofInstances_ord_eq_zero_iff u'.ne_zero).mp h

/-- A ring homomorphism of nonarchimedean local fields reflects elements of valuation one. -/
theorem valuation_eq_one_of_ringHom {K L : Type*} [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [Field L] [ValuativeRel L] [TopologicalSpace L]
    [IsNonarchimedeanLocalField L] (g : K →+* L) {x : K}
    (hx : ValuativeRel.valuation L (g x) = 1) : ValuativeRel.valuation K x = 1 := by
  have hx0 : x ≠ 0 := by
    intro h
    rw [h, map_zero, map_zero] at hx
    exact zero_ne_one hx
  have h1 := LocalFieldRingHom.valuation_le_one_of_map g hx.le
  have h2 := LocalFieldRingHom.valuation_le_one_of_map g (x := x⁻¹)
    (by rw [map_inv₀, map_inv₀, hx, inv_one])
  rw [map_inv₀] at h2
  have hv0 : ValuativeRel.valuation K x ≠ 0 := (map_ne_zero _).mpr hx0
  exact le_antisymm h1 ((inv_le_one₀ (zero_lt_iff.mpr hv0)).mp h2)

namespace UnramifiedEtaleCoordinates

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] (E : UnramifiedEtaleCoordinates F)

/-- The units of order zero in every component. -/
def unitsOrdZero : Subgroup E.Lˣ where
  carrier := {x | E.HasConstantOrd x 0}
  mul_mem' {x y} hx hy := fun j => by
    rw [E.ord_units_mul_apply, hx j, hy j, add_zero]
  one_mem' := fun j => by
    simp [LocalFieldData.ord]
  inv_mem' {x} hx := fun j => by
    rw [E.ord_units_inv_apply, hx j, neg_zero]

theorem mem_unitsOrdZero_iff (x : E.Lˣ) : x ∈ E.unitsOrdZero ↔ E.HasConstantOrd x 0 := Iff.rfl

/-- The order at one component, as a homomorphism on units. -/
def ordHom (j : E.I) : E.Lˣ →* Multiplicative ℤ where
  toFun x := Multiplicative.ofAdd ((E.localData j).ord ((x : E.L) j))
  map_one' := by simp [LocalFieldData.ord]
  map_mul' x y := by rw [E.ord_units_mul_apply, ofAdd_add]

theorem ordHom_apply (j : E.I) (x : E.Lˣ) :
    E.ordHom j x = Multiplicative.ofAdd ((E.localData j).ord ((x : E.L) j)) := rfl

/-- The unit with coordinate `ϖ ^ v j` at each component `j`. -/
def powUnitsHom (ϖ : Fˣ) : Multiplicative (E.I → ℤ) →* E.Lˣ :=
  MulEquiv.piUnits.symm.toMonoidHom.comp (MonoidHom.pi fun j =>
    (zpowersHom (E.B j)ˣ (Units.map (algebraMap F (E.B j)).toMonoidHom ϖ)).comp
      (AddMonoidHom.toMultiplicative (Pi.evalAddMonoidHom (fun _ : E.I => ℤ) j)))

theorem powUnitsHom_apply (ϖ : Fˣ) (v : Multiplicative (E.I → ℤ)) (j : E.I) :
    ((E.powUnitsHom ϖ v : E.Lˣ) : E.L) j =
      algebraMap F (E.B j) (ϖ : F) ^ (Multiplicative.toAdd v j) := by
  change (((Units.map (algebraMap F (E.B j)).toMonoidHom ϖ) ^ (Multiplicative.toAdd v j) :
    (E.B j)ˣ) : E.B j) = _
  rw [Units.val_zpow_eq_zpow_val]
  rfl

variable {E}

theorem ord_powUnitsHom {ϖ : Fˣ} (hϖ : (LocalFieldData.ofInstances F).ord (ϖ : F) = 1)
    (v : Multiplicative (E.I → ℤ)) (j : E.I) :
    (E.localData j).ord (((E.powUnitsHom ϖ v : E.Lˣ) : E.L) j) = Multiplicative.toAdd v j := by
  rw [E.powUnitsHom_apply, localFieldData_ord_zpow, E.ord_algebraMap, hϖ, mul_one]

/-- A unit is a power of the uniformizer at each component times a unit of order zero. -/
theorem inv_powUnitsHom_mul_mem {ϖ : Fˣ} (hϖ : (LocalFieldData.ofInstances F).ord (ϖ : F) = 1)
    (x : E.Lˣ) :
    (E.powUnitsHom ϖ (Multiplicative.ofAdd fun j => (E.localData j).ord ((x : E.L) j)))⁻¹ * x ∈
      E.unitsOrdZero := fun j => by
  rw [E.ord_units_mul_apply, E.ord_units_inv_apply, ord_powUnitsHom hϖ, toAdd_ofAdd,
    neg_add_cancel]

/-- If the coboundary of a unit has order zero, so has its quotient by each conjugate. -/
theorem map_pow_div_mem_unitsOrdZero (σ : E.L ≃ₐ[F] E.L) (x : E.Lˣ)
    (hx : Units.map σ.toMonoidHom x / x ∈ E.unitsOrdZero) (k : ℕ) :
    Units.map (σ ^ k).toMonoidHom x / x ∈ E.unitsOrdZero := by
  induction k with
  | zero =>
    have h : Units.map (σ ^ 0).toMonoidHom x = x := Units.ext (by simp)
    rw [h, div_self']
    exact E.unitsOrdZero.one_mem
  | succ k ih =>
    have h1 : Units.map (σ ^ (k + 1)).toMonoidHom x =
        Units.map (σ ^ k).toMonoidHom (Units.map σ.toMonoidHom x) :=
      Units.ext (by simp [pow_succ, AlgEquiv.mul_apply])
    have h2 : Units.map (σ ^ (k + 1)).toMonoidHom x / x =
        Units.map (σ ^ k).toMonoidHom (Units.map σ.toMonoidHom x / x) *
          (Units.map (σ ^ k).toMonoidHom x / x) := by
      rw [h1, map_div, div_mul_div_cancel]
    rw [h2]
    exact E.unitsOrdZero.mul_mem (E.hasConstantOrd_zero_algEquiv (σ ^ k) _ hx) ih

/-- If the coboundary of `x` has order zero, then `l · ord_j x` is the order of the norm of `x`
at every component. -/
theorem natCast_mul_ord_eq {σ : E.L ≃ₐ[F] E.L} {l : ℕ} (hσ : IsCyclicAlgebra σ l) (x : E.Lˣ)
    (hx : Units.map σ.toMonoidHom x / x ∈ E.unitsOrdZero) (j : E.I) :
    (l : ℤ) * (E.localData j).ord ((x : E.L) j) =
      (LocalFieldData.ofInstances F).ord (Algebra.norm F (x : E.L)) := by
  classical
  let w : E.Lˣ := ∏ k ∈ Finset.range l, (Units.map (σ ^ k).toMonoidHom x / x)
  have hw : w ∈ E.unitsOrdZero :=
    Subgroup.prod_mem _ fun k _ => map_pow_div_mem_unitsOrdZero σ x hx k
  have hwx : w * x ^ l = ∏ k ∈ Finset.range l, Units.map (σ ^ k).toMonoidHom x := by
    simp only [w, Finset.prod_div_distrib, Finset.prod_const, Finset.card_range, div_mul_cancel]
  have hprod : ((w * x ^ l : E.Lˣ) : E.L) = algebraMap F E.L (Algebra.norm F (x : E.L)) := by
    rw [← hσ.prod_powers_eq_algebraMap_norm, hwx, Units.coe_prod]
    rfl
  have h1 : (E.localData j).ord (((w * x ^ l : E.Lˣ) : E.L) j) =
      (LocalFieldData.ofInstances F).ord (Algebra.norm F (x : E.L)) := by
    rw [hprod]
    exact E.ord_algebraMap j _
  have h2 : E.ordHom j (w * x ^ l) = E.ordHom j w * E.ordHom j x ^ l := by
    rw [map_mul, map_pow]
  have h3 : E.ordHom j w = 1 := by
    rw [ordHom_apply, hw j]
    rfl
  rw [h3, one_mul] at h2
  have h4 := congrArg Multiplicative.toAdd h2
  simp only [ordHom_apply, toAdd_ofAdd, toAdd_pow, nsmul_eq_mul] at h4
  rw [← h1, h4]

/-- A unit whose coboundary has order zero is a base scalar times a unit of order zero. -/
theorem exists_div_algebraMap_mem_unitsOrdZero {σ : E.L ≃ₐ[F] E.L} {l : ℕ}
    (hσ : IsCyclicAlgebra σ l) (x : E.Lˣ)
    (hx : Units.map σ.toMonoidHom x / x ∈ E.unitsOrdZero) :
    ∃ c : Fˣ, x / Units.map (algebraMap F E.L).toMonoidHom c ∈ E.unitsOrdZero := by
  obtain ⟨j₀⟩ : Nonempty E.I := inferInstance
  have hl : (l : ℤ) ≠ 0 := by exact_mod_cast hσ.pos.ne'
  obtain ⟨c, hc0, hck⟩ := (LocalFieldData.ofInstances F).ord_surjective_nonzero
    ((E.localData j₀).ord ((x : E.L) j₀))
  refine ⟨Units.mk0 c hc0, fun j => ?_⟩
  have hj : (E.localData j).ord ((x : E.L) j) = (E.localData j₀).ord ((x : E.L) j₀) :=
    mul_left_cancel₀ hl ((natCast_mul_ord_eq hσ x hx j).trans (natCast_mul_ord_eq hσ x hx j₀).symm)
  rw [div_eq_mul_inv, E.ord_units_mul_apply, E.ord_units_inv_apply]
  change _ + -(E.localData j).ord (algebraMap F (E.B j) c) = 0
  rw [E.ord_algebraMap, hck, hj, add_neg_cancel]

/-- The norm of a unit of order zero has order zero. -/
theorem ord_norm_eq_zero {σ : E.L ≃ₐ[F] E.L} {l : ℕ} (hσ : IsCyclicAlgebra σ l) (u : E.Lˣ)
    (hu : u ∈ E.unitsOrdZero) :
    (LocalFieldData.ofInstances F).ord (Algebra.norm F (u : E.L)) = 0 := by
  obtain ⟨j₀⟩ : Nonempty E.I := inferInstance
  have hx : Units.map σ.toMonoidHom u / u ∈ E.unitsOrdZero :=
    E.unitsOrdZero.div_mem (E.hasConstantOrd_zero_algEquiv σ u hu) hu
  rw [← natCast_mul_ord_eq hσ u hx j₀, hu j₀, mul_zero]

/-- An algebra automorphism permutes the component fields. -/
theorem exists_equiv_apply (σ : E.L ≃ₐ[F] E.L) :
    ∃ (π : E.I ≃ E.I) (g : ∀ j, E.B (π j) →+* E.B j),
      (∀ j c, g j (algebraMap F (E.B (π j)) c) = algebraMap F (E.B j) c) ∧
      ∀ j (x : E.L), σ x j = g j (x (π j)) := by
  classical
  have h (j : E.I) := LocalFieldRingHom.exists_eq_comp_eval
    ((Pi.evalRingHom E.B j).comp (σ : E.L →+* E.L))
  choose π g hg using h
  have hσ (j : E.I) (x : E.L) : σ x j = g j (x (π j)) := hg j x
  have hsurj : Function.Surjective π := by
    intro j
    by_contra hj
    push Not at hj
    have h0 : σ (Pi.single j 1 : E.L) = 0 := by
      funext k
      rw [hσ, Pi.single_eq_of_ne (hj k), map_zero]
      rfl
    have h1 : (Pi.single j 1 : E.L) = 0 := σ.injective (by rw [h0, map_zero])
    have h2 := congrFun h1 j
    rw [Pi.single_eq_same] at h2
    exact one_ne_zero h2
  refine ⟨Equiv.ofBijective π ⟨Finite.injective_iff_surjective.mpr hsurj, hsurj⟩, g,
    fun j c => ?_, hσ⟩
  have := hσ j (algebraMap F E.L c)
  rw [AlgEquiv.commutes] at this
  exact this.symm

/-- A set of components invariant under the permutation of a cyclic generator is empty or
everything. -/
theorem eq_empty_or_eq_univ {σ : E.L ≃ₐ[F] E.L} {l : ℕ} (hσ : IsCyclicAlgebra σ l)
    (π : E.I ≃ E.I) (g : ∀ j, E.B (π j) →+* E.B j) (hg : ∀ j (x : E.L), σ x j = g j (x (π j)))
    (S : Set E.I) (hS : ∀ j, π j ∈ S ↔ j ∈ S) : S = ∅ ∨ S = Set.univ := by
  classical
  let e : E.L := fun j => if j ∈ S then 1 else 0
  have he : σ e = e := by
    funext j
    rw [hg]
    by_cases hj : j ∈ S
    · simp only [e, (hS j).mpr hj, hj, ↓reduceIte, map_one]
    · simp only [e, mt (hS j).mp hj, hj, ↓reduceIte, map_zero]
  obtain ⟨c, hc⟩ := hσ.2.2.2.2 e he
  have hce (j : E.I) : algebraMap F (E.B j) c = e j := congrFun hc j
  obtain ⟨j₀⟩ : Nonempty E.I := inferInstance
  have hcc : c * c = c := (algebraMap F (E.B j₀)).injective (by
    rw [map_mul, hce]
    simp only [e]
    split_ifs <;> simp)
  rcases IsIdempotentElem.iff_eq_zero_or_one.mp hcc with h0 | h1
  · left
    ext j
    simp only [Set.mem_empty_iff_false, iff_false]
    intro hj
    have := hce j
    simp only [h0, map_zero, e, hj, ↓reduceIte] at this
    exact zero_ne_one this
  · right
    ext j
    simp only [Set.mem_univ, iff_true]
    by_contra hj
    have := hce j
    simp only [h1, map_one, e, hj, ↓reduceIte] at this
    exact one_ne_zero this

/-- An algebra automorphism permutes the coordinates of the uniformizer powers. -/
theorem map_powUnitsHom (σ : E.L ≃ₐ[F] E.L) (π : E.I ≃ E.I) (g : ∀ j, E.B (π j) →+* E.B j)
    (hgc : ∀ j c, g j (algebraMap F (E.B (π j)) c) = algebraMap F (E.B j) c)
    (hg : ∀ j (x : E.L), σ x j = g j (x (π j))) (ϖ : Fˣ) (v : Multiplicative (E.I → ℤ)) :
    Units.map σ.toMonoidHom (E.powUnitsHom ϖ v) =
      E.powUnitsHom ϖ (Multiplicative.ofAdd fun j => Multiplicative.toAdd v (π j)) := by
  apply Units.ext
  funext j
  change σ ((E.powUnitsHom ϖ v : E.Lˣ) : E.L) j = _
  rw [hg, E.powUnitsHom_apply, E.powUnitsHom_apply, map_zpow₀, hgc]
  rfl

/-- An algebra automorphism moves the orders along its permutation of the components. -/
theorem ord_map_apply (σ : E.L ≃ₐ[F] E.L) (π : E.I ≃ E.I) (g : ∀ j, E.B (π j) →+* E.B j)
    (hgc : ∀ j c, g j (algebraMap F (E.B (π j)) c) = algebraMap F (E.B j) c)
    (hg : ∀ j (x : E.L), σ x j = g j (x (π j))) (x : E.Lˣ) (j : E.I) :
    (E.localData j).ord (((Units.map σ.toMonoidHom x : E.Lˣ) : E.L) j) =
      (E.localData (π j)).ord ((x : E.L) (π j)) := by
  obtain ⟨ϖ, hϖ0, hϖ⟩ := (LocalFieldData.ofInstances F).ord_surjective_nonzero 1
  set ϖu : Fˣ := Units.mk0 ϖ hϖ0
  have hϖu : (LocalFieldData.ofInstances F).ord (ϖu : F) = 1 := hϖ
  set P := E.powUnitsHom ϖu (Multiplicative.ofAdd fun j => (E.localData j).ord ((x : E.L) j))
  have hu := inv_powUnitsHom_mul_mem hϖu x
  have hσx : Units.map σ.toMonoidHom x =
      Units.map σ.toMonoidHom P * Units.map σ.toMonoidHom (P⁻¹ * x) := by
    rw [← map_mul, mul_inv_cancel_left]
  have hσu := E.hasConstantOrd_zero_algEquiv σ _ hu
  rw [hσx, E.ord_units_mul_apply, map_powUnitsHom σ π g hgc hg, ord_powUnitsHom hϖu]
  have h0 : (E.localData j).ord
      (((Units.map σ.toMonoidHom (P⁻¹ * x) : E.Lˣ) : E.L) j) = 0 := hσu j
  rw [h0, add_zero]
  simp only [toAdd_ofAdd]

end UnramifiedEtaleCoordinates

namespace SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel S n)

/-- Squares are multipliers. -/
theorem sq_mem_range_multiplier (t : Sˣ) : t ^ 2 ∈ C.multiplier.range := by
  apply C.normImage_le_range_multiplier
  refine (C.mem_normImage_iff _).2 ⟨Units.map C.scalar.toMonoidHom t, ?_⟩
  change C.scalar (t : S) * C.unitary.coefficientConjugation (C.scalar (t : S)) =
    C.scalar ((t ^ 2 : Sˣ) : S)
  rw [C.coefficientConjugation_scalar, Units.val_pow_eq_pow_val, map_pow, sq]

end SimilitudeModel

namespace UnramifiedSimilitudeDatum

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] (R : UnramifiedSimilitudeDatum F n)

/-- A scalar point whose coefficient and multiplier are fixed is fixed by the cyclic action. -/
theorem action_scalarPoint_of_fixed (t : R.extension.Lˣ) (m : R.upper.Mˣ)
    (hm : (m : R.upper.M) * R.upper.unitary.coefficientConjugation m = R.upper.scalar t)
    (hmσ : R.coefficientAction (m : R.upper.M) = m) (htσ : R.generator (t : R.extension.L) = t) :
    R.action (R.upper.scalarPoint t m hm) = R.upper.scalarPoint t m hm := by
  apply Subtype.ext
  apply Prod.ext
  · change R.upper.matrixUnit (R.action _) = R.upper.matrixUnit (R.upper.scalarPoint t m hm)
    rw [R.action_matrixUnit]
    apply Units.ext
    funext k i j
    have h1 := R.ambientAction_pow_apply 1 (R.upper.matrixUnit (R.upper.scalarPoint t m hm)) k i j
    rw [pow_one, pow_one] at h1
    change (R.ambientAction _).val k i j = _
    rw [h1]
    have h2 : (fun w => (R.upper.matrixUnit (R.upper.scalarPoint t m hm)).val w i j) =
        if i = j then (m : R.upper.M) else 0 := by
      funext w
      rw [R.upper.matrixUnit_scalarPoint_apply, Matrix.diagonal_apply]
      split_ifs <;> rfl
    rw [h2, R.upper.matrixUnit_scalarPoint_apply, Matrix.diagonal_apply]
    split_ifs
    · rw [hmσ]
    · rw [map_zero]
      rfl
  · change R.upper.multiplier (R.action _) = t
    rw [R.action_multiplier]
    exact Units.ext htσ

/-- A multiplier of order zero fixed by the generator is the multiplier of a central point of
the hyperspecial level fixed by the cyclic action. -/
theorem exists_fixed_central (t : R.extension.Lˣ) (ht : t ∈ R.extension.unitsOrdZero)
    (hσ : Units.map R.generator.toRingHom.toMonoidHom t = t) :
    ∃ z ∈ R.upper.K.subgroup, (∀ g, z * g = g * z) ∧ R.action z = z ∧
      R.upper.multiplier z = t := by
  obtain ⟨a, rfl⟩ := R.exists_unitsMap_eq_of_fixed t hσ
  obtain ⟨j⟩ : Nonempty R.extension.I := inferInstance
  have hord : (LocalFieldData.ofInstances F).ord (a : F) = 0 := by
    have h := ht j
    change (R.extension.localData j).ord (algebraMap F (R.extension.B j) a) = 0 at h
    rwa [R.extension.ord_algebraMap] at h
  obtain ⟨m₀, hm₀, hv₀⟩ := R.base.exists_integral_norm a
    ((R.valuation_base_scalar_eq_one_iff a).mpr hord)
  let m : R.upper.Mˣ := Units.map R.coefficientExtend.toMonoidHom m₀
  have hm : (m : R.upper.M) * R.upper.unitary.coefficientConjugation m =
      R.upper.scalar (Units.map (algebraMap F R.extension.L).toMonoidHom a : R.extension.Lˣ) := by
    change R.coefficientExtend (m₀ : R.base.M) *
        R.upper.unitary.coefficientConjugation (R.coefficientExtend (m₀ : R.base.M)) =
      R.upper.scalar (algebraMap F R.extension.L a)
    rw [← R.coefficientExtend_conj, ← map_mul, hm₀, R.coefficientExtend_scalar]
  have hv (w : R.upper.unitary.W) :
      ValuativeRel.valuation (R.upper.unitary.B w) ((m : R.upper.M) w) = 1 := by
    change ValuativeRel.valuation _ (R.coefficientExtend (m₀ : R.base.M) w) = 1
    rw [R.coefficientExtend_apply]
    exact valuation_ringHom_eq_one _ (hv₀ _)
  refine ⟨R.upper.scalarPoint _ m hm, R.upper.scalarPoint_mem_K _ m hm hv,
    R.upper.scalarPoint_commute _ m hm, R.action_scalarPoint_of_fixed _ m hm ?_ ?_, rfl⟩
  · exact R.coefficientAction_extend _
  · exact R.generator.commutes (a : F)

end UnramifiedSimilitudeDatum

namespace SimilitudeChartDatum

variable {F₀ : Type*} [Field F₀] [CharZero F₀] [TopologicalSpace F₀] [ValuativeRel F₀]
  [IsNonarchimedeanLocalField F₀] {I : Type*}
  {F : I → Type*} [∀ i, Field (F i)] [∀ i, CharZero (F i)] [∀ i, Algebra F₀ (F i)]
  [∀ i, TopologicalSpace (F i)] [∀ i, ValuativeRel (F i)]
  [∀ i, IsNonarchimedeanLocalField (F i)]
  {n : ℕ} (D : SimilitudeChartDatum (F₀ := F₀) F n)

/-- The common scalars of order zero have order zero in every relative coordinate. -/
theorem scalarsₑ_mem_unitsOrdZero (s : D.extension.Lˣ) (hs : s ∈ D.extension.unitsOrdZero)
    (i : I) : D.scalarsₑ s i ∈ (D.relative i).extension.unitsOrdZero := by
  obtain ⟨h1, h2⟩ := (D.extension.ord_eq_zero_iff_hasCompactPowers s).mp hs
  have hc : Continuous (D.scalarRingHomₑ i).toMonoidHom := D.continuous_scalarRingHomₑ i
  refine ((D.relative i).extension.ord_eq_zero_iff_hasCompactPowers _).mpr ⟨?_, ?_⟩
  · rw [D.scalarsₑ_apply]
    exact h1.map _ hc
  · rw [← Pi.inv_apply, ← map_inv, D.scalarsₑ_apply]
    exact h2.map _ hc

/-- Squares are extension multipliers. -/
theorem sq_mem_Bₑ (b : D.Aₑ) : b ^ 2 ∈ D.Bₑ :=
  (D.mem_Bₑ_iff _).2 fun i => (D.relative i).upper.sq_mem_range_multiplier (b i)

/-- Base-changed multipliers are fixed by the cyclic action. -/
theorem scalarAction_extendScalars (a : D.A₀) :
    D.scalarAction (D.extendScalars a) = D.extendScalars a := by
  funext i
  apply Units.ext
  exact (D.relative i).generator.commutes ((a i : F i))

/-- The common multipliers whose coordinates are extension multipliers. -/
def commonMultipliers : Subgroup D.extension.Lˣ := D.Bₑ.comap D.scalarsₑ

variable [NeZero n]

/-- The extension multipliers of the product level are the units of order zero. -/
theorem mem_map_νₑ_Kₑ_iff (b : D.Aₑ) :
    b ∈ D.Kₑ.map D.νₑ ↔ ∀ i, b i ∈ (D.relative i).extension.unitsOrdZero := by
  constructor
  · rintro ⟨k, hk, rfl⟩ i j
    exact congrFun (congrFun (D.multiplierOrdₑ_νₑ_of_mem_K hk) i) j
  · intro h
    have hz (i : I) := (D.relative i).upper.exists_central_of_valuation_eq_one (b i)
      (((D.relative i).valuation_upper_scalar_eq_one_iff _).mpr (h i))
    choose z hzK _ _ hz using hz
    exact ⟨z, (Subgroup.mem_pi _).mpr fun i _ => hzK i, funext hz⟩

/-- The cyclic action preserves and reflects extension multipliers. -/
theorem scalarAction_mem_Bₑ_iff (b : D.Aₑ) : D.scalarAction b ∈ D.Bₑ ↔ b ∈ D.Bₑ := by
  constructor
  · rintro ⟨p, hp⟩
    refine ⟨D.action.symm p, D.scalarAction.injective ?_⟩
    rw [← D.νₑ_action, MulEquiv.apply_symm_apply, hp]
  · rintro ⟨p, rfl⟩
    exact ⟨D.action p, D.νₑ_action p⟩

/-- Units of order zero are common multipliers. -/
theorem unitsOrdZero_le_commonMultipliers :
    D.extension.unitsOrdZero ≤ D.commonMultipliers := fun s hs => D.scalarsₑ_mem_Bₑ s hs

omit [NeZero n] in
/-- Squares are common multipliers. -/
theorem sq_mem_commonMultipliers (s : D.extension.Lˣ) : s ^ 2 ∈ D.commonMultipliers := by
  change D.scalarsₑ (s ^ 2) ∈ D.Bₑ
  rw [map_pow]
  exact D.sq_mem_Bₑ _

/-- The cyclic generator preserves and reflects common multipliers. -/
theorem generator_mem_commonMultipliers_iff (s : D.extension.Lˣ) :
    Units.map D.generator.toRingHom.toMonoidHom s ∈ D.commonMultipliers ↔
      s ∈ D.commonMultipliers := by
  change D.scalarsₑ _ ∈ D.Bₑ ↔ D.scalarsₑ s ∈ D.Bₑ
  rw [← D.scalarAction_scalarsₑ_eq, D.scalarAction_mem_Bₑ_iff]

omit [NeZero n] in
/-- Replacing all coordinates but one by `1` keeps a common multiplier. -/
theorem restrict_mem_commonMultipliers [DecidableEq D.extension.I] {x : D.extension.Lˣ}
    (hx : x ∈ D.commonMultipliers) (l : D.extension.I) :
    (MulEquiv.piUnits.symm fun j => if j = l then MulEquiv.piUnits x j else 1 :
      D.extension.Lˣ) ∈ D.commonMultipliers := by
  set y : D.extension.Lˣ := MulEquiv.piUnits.symm fun j => if j = l then MulEquiv.piUnits x j else 1
  refine (D.mem_Bₑ_iff _).2 fun i => ?_
  rcases Nat.even_or_odd n with hn | hn
  · rw [(D.relative i).upper.range_multiplier_eq_top_of_even hn]
    exact Subgroup.mem_top _
  · have hxi := (D.mem_Bₑ_iff _).1 hx i
    rw [(D.relative i).upper.range_multiplier_eq_normImage_of_odd hn,
      SimilitudeModel.mem_normImage_iff_forall_fixed] at hxi ⊢
    intro w h
    obtain ⟨j, g, hg⟩ := LocalFieldRingHom.exists_eq_comp_eval
      ((Pi.evalRingHom _ w).comp ((D.relative i).upper.scalar.comp (D.scalarRingHomₑ i)))
    have hy : (D.relative i).upper.scalar (D.scalarsₑ y i : (D.relative i).extension.L) w =
        g ((y : D.extension.L) j) := hg _
    have hx' : (D.relative i).upper.scalar (D.scalarsₑ x i : (D.relative i).extension.L) w =
        g ((x : D.extension.L) j) := hg _
    by_cases hj : j = l
    · obtain ⟨z, hz⟩ := hxi w h
      refine ⟨z, hz.trans ?_⟩
      rw [hy, hx']
      congr 1
      change _ = ((if j = l then MulEquiv.piUnits x j else 1 : (D.extension.B j)ˣ) :
        D.extension.B j)
      split_ifs
      rfl
    · refine ⟨1, ?_⟩
      rw [hy]
      change _ = g ((if j = l then MulEquiv.piUnits x j else 1 : (D.extension.B j)ˣ) :
        D.extension.B j)
      split_ifs
      rw [Units.val_one, map_one, Units.val_one, map_one, one_mul]

/-- A unit all of whose coordinates have even order is a common multiplier. -/
theorem mem_commonMultipliers_of_even (y : D.extension.Lˣ)
    (hy : ∀ j, Even ((D.extension.localData j).ord ((y : D.extension.L) j))) :
    y ∈ D.commonMultipliers := by
  obtain ⟨ϖ, hϖ0, hϖ⟩ := (LocalFieldData.ofInstances F₀).ord_surjective_nonzero 1
  set u : F₀ˣ := Units.mk0 ϖ hϖ0
  have hu : (LocalFieldData.ofInstances F₀).ord (u : F₀) = 1 := hϖ
  choose w hw using hy
  have h := D.extension.inv_powUnitsHom_mul_mem hu y
  have hsq : D.extension.powUnitsHom u (Multiplicative.ofAdd fun j =>
      (D.extension.localData j).ord ((y : D.extension.L) j)) =
      D.extension.powUnitsHom u (Multiplicative.ofAdd w) ^ 2 := by
    rw [← map_pow, pow_two, ← ofAdd_add]
    congr 2
    funext j
    exact hw j
  have h2 : D.extension.powUnitsHom u (Multiplicative.ofAdd fun j =>
      (D.extension.localData j).ord ((y : D.extension.L) j)) ∈ D.commonMultipliers := by
    rw [hsq]
    exact D.sq_mem_commonMultipliers _
  have := D.commonMultipliers.mul_mem h2 (D.unitsOrdZero_le_commonMultipliers h)
  rwa [mul_inv_cancel_left] at this

/-- If no coordinate uniformizer is a common multiplier, then every common multiplier has
even order in every coordinate. -/
theorem even_ord_of_mem_commonMultipliers [DecidableEq D.extension.I] {ϖ : F₀ˣ}
    (hϖ : (LocalFieldData.ofInstances F₀).ord (ϖ : F₀) = 1)
    (hp : ∀ j, D.extension.powUnitsHom ϖ (Multiplicative.ofAdd (Pi.single j 1)) ∉
      D.commonMultipliers)
    {x : D.extension.Lˣ} (hx : x ∈ D.commonMultipliers) (l : D.extension.I) :
    Even ((D.extension.localData l).ord ((x : D.extension.L) l)) := by
  set r : D.extension.Lˣ :=
    MulEquiv.piUnits.symm fun j => if j = l then MulEquiv.piUnits x j else 1 with hr_def
  have hr : r ∈ D.commonMultipliers := D.restrict_mem_commonMultipliers hx l
  set k := (D.extension.localData l).ord ((x : D.extension.L) l) with hk
  set p := D.extension.powUnitsHom ϖ (Multiplicative.ofAdd (Pi.single l 1)) with hp_def
  have hordr : (fun j => (D.extension.localData j).ord ((r : D.extension.L) j)) =
      Pi.single l k := by
    funext j
    by_cases hj : j = l
    · subst hj
      have hrj : ((r : D.extension.L) j) = (x : D.extension.L) j := by
        change ((if j = j then MulEquiv.piUnits x j else 1 : (D.extension.B j)ˣ) :
          D.extension.B j) = _
        simp only [↓reduceIte]
        rfl
      rw [hrj, Pi.single_eq_same]
    · have hrj : ((r : D.extension.L) j) = 1 := by
        change ((if j = l then MulEquiv.piUnits x j else 1 : (D.extension.B j)ˣ) :
          D.extension.B j) = _
        simp only [hj, ↓reduceIte, Units.val_one]
      rw [hrj, Pi.single_eq_of_ne hj]
      simp [LocalFieldData.ord]
  have hpk : D.extension.powUnitsHom ϖ (Multiplicative.ofAdd fun j =>
      (D.extension.localData j).ord ((r : D.extension.L) j)) = p ^ k := by
    rw [hordr, hp_def, ← map_zpow, ← ofAdd_zsmul]
    congr 2
    funext j
    by_cases hj : j = l
    · subst hj
      simp
    · simp [Pi.single_eq_of_ne hj]
  have hu := D.extension.inv_powUnitsHom_mul_mem hϖ r
  rw [hpk] at hu
  have hpkH : p ^ k ∈ D.commonMultipliers := by
    have := D.commonMultipliers.mul_mem hr
      (D.commonMultipliers.inv_mem (D.unitsOrdZero_le_commonMultipliers hu))
    rwa [mul_inv_rev, inv_inv, mul_inv_cancel_left] at this
  by_contra hodd
  obtain ⟨m, hm⟩ := Int.not_even_iff_odd.mp hodd
  apply hp l
  change p ∈ D.commonMultipliers
  have hsq := D.commonMultipliers.inv_mem (D.sq_mem_commonMultipliers (p ^ m))
  have := D.commonMultipliers.mul_mem hpkH hsq
  rw [hm] at this
  convert this using 1
  group

/-- A common multiplier with trivial cyclic norm is the coboundary of a common multiplier. -/
theorem exists_div_eq_mem_commonMultipliers (s : D.extension.Lˣ) (hs : s ∈ D.commonMultipliers)
    (hN : Algebra.norm F₀ (s : D.extension.L) = 1) :
    ∃ y ∈ D.commonMultipliers, Units.map D.generator.toRingHom.toMonoidHom y / y = s := by
  classical
  have := Fintype.ofFinite D.extension.I
  obtain ⟨y₁, key⟩ : ∃ y₁ : D.extension.Lˣ,
      Units.map D.generator.toRingHom.toMonoidHom y₁ / y₁ = s := by
    obtain ⟨y₀, hy₀⟩ := D.cyclic.exists_unit_div_sigma_eq_of_algebraNorm_eq_one s hN
    refine ⟨y₀⁻¹, ?_⟩
    rw [map_inv, inv_div_inv]
    exact hy₀
  obtain ⟨ϖ, hϖ0, hϖ⟩ := (LocalFieldData.ofInstances F₀).ord_surjective_nonzero 1
  set u : F₀ˣ := Units.mk0 ϖ hϖ0
  have hu : (LocalFieldData.ofInstances F₀).ord (u : F₀) = 1 := hϖ
  obtain ⟨π, g, hgc, hg⟩ := D.extension.exists_equiv_apply D.generator
  set p : D.extension.I → D.extension.Lˣ := fun j =>
    D.extension.powUnitsHom u (Multiplicative.ofAdd (Pi.single j 1)) with hp_def
  have hσp (j : D.extension.I) :
      Units.map D.generator.toRingHom.toMonoidHom (p (π j)) = p j := by
    change Units.map D.generator.toMonoidHom _ = _
    rw [D.extension.map_powUnitsHom D.generator π g hgc hg]
    congr 2
    funext k
    simp only [toAdd_ofAdd, Pi.single_apply, π.injective.eq_iff]
  by_cases hT : ∃ j, p j ∈ D.commonMultipliers
  · have hall : ∀ j, p j ∈ D.commonMultipliers := by
      have hS : ∀ j, π j ∈ ({j | p j ∈ D.commonMultipliers} : Set D.extension.I) ↔
          j ∈ ({j | p j ∈ D.commonMultipliers} : Set D.extension.I) := fun j => by
        change p (π j) ∈ D.commonMultipliers ↔ p j ∈ D.commonMultipliers
        rw [← hσp j, D.generator_mem_commonMultipliers_iff]
      rcases D.extension.eq_empty_or_eq_univ D.cyclic π g hg _ hS with h | h
      · obtain ⟨j, hj⟩ := hT
        have : j ∈ ({j | p j ∈ D.commonMultipliers} : Set D.extension.I) := hj
        rw [h] at this
        exact this.elim
      · intro j
        have : j ∈ ({j | p j ∈ D.commonMultipliers} : Set D.extension.I) :=
          h ▸ Set.mem_univ j
        exact this
    refine ⟨y₁, ?_, key⟩
    have hpow (v : Multiplicative (D.extension.I → ℤ)) :
        D.extension.powUnitsHom u v ∈ D.commonMultipliers := by
      have hv : v = ∏ j, (Multiplicative.ofAdd (Pi.single j (1 : ℤ))) ^
          (Multiplicative.toAdd v j) := by
        apply Multiplicative.toAdd.injective
        rw [toAdd_prod]
        funext k
        simp [Finset.sum_apply, Pi.single_apply]
      rw [hv, map_prod]
      exact Subgroup.prod_mem _ fun j _ => by
        rw [map_zpow]
        exact zpow_mem (hall j) _
    have := D.commonMultipliers.mul_mem (hpow (Multiplicative.ofAdd fun j =>
        (D.extension.localData j).ord ((y₁ : D.extension.L) j)))
      (D.unitsOrdZero_le_commonMultipliers (D.extension.inv_powUnitsHom_mul_mem hu y₁))
    rwa [mul_inv_cancel_left] at this
  · push Not at hT
    have hev := fun x (hx : x ∈ D.commonMultipliers) l =>
      D.even_ord_of_mem_commonMultipliers hu hT hx l
    have hpar (j : D.extension.I) :
        Even ((D.extension.localData (π j)).ord ((y₁ : D.extension.L) (π j))) ↔
          Even ((D.extension.localData j).ord ((y₁ : D.extension.L) j)) := by
      have h1 := hev s hs j
      have h2 : (D.extension.localData j).ord ((s : D.extension.L) j) =
          (D.extension.localData (π j)).ord ((y₁ : D.extension.L) (π j)) -
            (D.extension.localData j).ord ((y₁ : D.extension.L) j) := by
        rw [← key, div_eq_mul_inv, D.extension.ord_units_mul_apply,
          D.extension.ord_units_inv_apply, sub_eq_add_neg]
        congr 1
        exact D.extension.ord_map_apply D.generator π g hgc hg y₁ j
      rw [h2] at h1
      exact Int.even_sub.mp h1
    rcases D.extension.eq_empty_or_eq_univ D.cyclic π g hg
        {j | Even ((D.extension.localData j).ord ((y₁ : D.extension.L) j))} hpar with h | h
    · set c : D.extension.Lˣ := Units.map (algebraMap F₀ D.extension.L).toMonoidHom u
      have hc : Units.map D.generator.toRingHom.toMonoidHom c = c :=
        Units.ext (D.generator.commutes (u : F₀))
      refine ⟨y₁ * c⁻¹, D.mem_commonMultipliers_of_even _ fun j => ?_, ?_⟩
      · have hj : j ∉ {j | Even ((D.extension.localData j).ord ((y₁ : D.extension.L) j))} :=
          h ▸ Set.notMem_empty j
        have hcj : (D.extension.localData j).ord ((c : D.extension.L) j) = 1 := by
          change (D.extension.localData j).ord (algebraMap F₀ (D.extension.B j) (u : F₀)) = 1
          rw [D.extension.ord_algebraMap, hu]
        rw [D.extension.ord_units_mul_apply, D.extension.ord_units_inv_apply c j, hcj,
          ← sub_eq_add_neg]
        exact (Int.not_even_iff_odd.mp hj).sub_odd odd_one
      · rw [map_mul, map_inv, hc, mul_div_mul_right_eq_div]
        exact key
    · refine ⟨y₁, D.mem_commonMultipliers_of_even _ fun j => ?_, key⟩
      have : j ∈ {j | Even ((D.extension.localData j).ord ((y₁ : D.extension.L) j))} :=
        h ▸ Set.mem_univ j
      exact this

/-- The multipliers of conjugators keeping the twisted chart are generated by the fixed
multipliers and the chart multipliers. -/
theorem Bₑσ_eq_sup [Nonempty I] (c : ChartMultiplierConstraint) :
    D.Bₑσ c = (D.Bₑ ⊓ D.scalarAction.toMonoidHom.eqLocus (MonoidHom.id D.Aₑ)) ⊔ D.Qₑ c := by
  apply le_antisymm
  · rintro b ⟨hbB, hbQ⟩
    have hQ : D.coboundary b ∈ D.Qₑ c := hbQ
    cases c with
    | one =>
      have h1 : D.coboundary b = 1 := Subgroup.mem_bot.1 hQ.2
      exact Subgroup.mem_sup_left ⟨hbB, div_eq_one.mp h1⟩
    | common =>
      obtain ⟨s, hs⟩ := hQ.2
      have hsH : s ∈ D.commonMultipliers := by
        change D.scalarsₑ s ∈ D.Bₑ
        rw [hs]
        exact hQ.1
      have hN : D.scalars₀ (D.commonNorm s) = 1 := by
        rw [← D.scalarNorm_scalarsₑ, hs]
        exact D.scalarNorm_coboundary b
      obtain ⟨i₀⟩ := ‹Nonempty I›
      have hN0 : Algebra.norm F₀ (s : D.extension.L) = 1 := by
        have h := congrArg Units.val (congrFun hN i₀)
        apply (algebraMap F₀ (F i₀)).injective
        rw [map_one]
        exact h
      obtain ⟨y, hyH, hy⟩ := D.exists_div_eq_mem_commonMultipliers s hsH hN0
      have hq : D.scalarsₑ y ∈ D.Qₑ .common := ⟨hyH, ⟨y, rfl⟩⟩
      have hfix : D.scalarAction (b * (D.scalarsₑ y)⁻¹) = b * (D.scalarsₑ y)⁻¹ := by
        have hb1 : D.scalarAction b = b * D.scalarsₑ s := by
          rw [hs, D.coboundary_apply, mul_div_cancel]
        have hX : D.scalarsₑ s *
            (D.scalarsₑ (Units.map D.generator.toRingHom.toMonoidHom y))⁻¹ =
            (D.scalarsₑ y)⁻¹ := by
          rw [← hy, map_div, div_eq_mul_inv,
            mul_comm (D.scalarsₑ (Units.map D.generator.toRingHom.toMonoidHom y)), mul_assoc,
            mul_inv_cancel, mul_one]
        rw [map_mul, map_inv, hb1, D.scalarAction_scalarsₑ_eq, mul_assoc, hX]
      have hf : b * (D.scalarsₑ y)⁻¹ ∈
          D.Bₑ ⊓ D.scalarAction.toMonoidHom.eqLocus (MonoidHom.id D.Aₑ) :=
        ⟨D.Bₑ.mul_mem hbB (D.Bₑ.inv_mem hyH), hfix⟩
      have := Subgroup.mul_mem_sup hf hq
      rwa [inv_mul_cancel_right] at this
  · refine sup_le ?_ (D.Qₑ_le_Bₑσ c)
    rintro b ⟨hbB, hbfix⟩
    refine ⟨hbB, ?_⟩
    have hfix : D.scalarAction b = b := hbfix
    change D.coboundary b ∈ D.Qₑ c
    rw [D.coboundary_apply, hfix, div_self']
    exact (D.Qₑ c).one_mem

/-- A fixed unit multiplier is the multiplier of a fixed central point of the hyperspecial
level. -/
theorem Kₑ_map_inf_fixed_le :
    (D.Kₑ.map D.νₑ) ⊓ D.scalarAction.toMonoidHom.eqLocus (MonoidHom.id D.Aₑ) ≤
      (D.Kₑ ⊓ Subgroup.center D.Pₑ ⊓ D.action.toMonoidHom.eqLocus (MonoidHom.id D.Pₑ)).map
        D.νₑ := by
  rintro b ⟨hbK, hbfix⟩
  have hb := (D.mem_map_νₑ_Kₑ_iff b).1 hbK
  have hfix : D.scalarAction b = b := hbfix
  have h (i : I) := (D.relative i).exists_fixed_central (b i) (hb i)
    (Units.ext (congrArg Units.val (congrFun hfix i)))
  choose z hzK hzc hzσ hzν using h
  refine ⟨z, ⟨⟨(Subgroup.mem_pi _).mpr fun i _ => hzK i, ?_⟩, ?_⟩, funext hzν⟩
  · refine Subgroup.mem_center_iff.mpr fun g => ?_
    funext i
    exact (hzc i (g i)).symm
  · change D.action z = z
    funext i
    exact hzσ i

/-- The level multipliers of the ordinary product lie in every centralizer. -/
theorem K₀_map_le_twistedCentralizer (x : D.P₀) :
    D.K₀.map D.ν₀ ≤ (twistedCentralizer (MonoidHom.id D.P₀) x).map D.ν₀ := by
  rintro _ ⟨k, hk, rfl⟩
  obtain ⟨z, -, -, hzc, hzν⟩ := D.exists_central₀ k hk
  refine ⟨z, ?_, hzν⟩
  change z⁻¹ * x * z = x
  rw [mul_assoc, ← hzc x, inv_mul_cancel_left]

/-- A multiplier whose coboundary has order zero is a fixed multiplier times a unit
multiplier. -/
theorem mem_sup_of_coboundary_mem (b : D.Aₑ) (hb : b ∈ D.Bₑ)
    (hcb : D.coboundary b ∈ D.Kₑ.map D.νₑ) :
    b ∈ (D.Bₑ ⊓ D.scalarAction.toMonoidHom.eqLocus (MonoidHom.id D.Aₑ)) ⊔ D.Kₑ.map D.νₑ := by
  have h (i : I) : ∃ a : (F i)ˣ, b i /
      Units.map (algebraMap (F i) (D.relative i).extension.L).toMonoidHom a ∈
        (D.relative i).extension.unitsOrdZero :=
    (D.relative i).extension.exists_div_algebraMap_mem_unitsOrdZero (D.relative i).cyclic
      (b i) ((D.mem_map_νₑ_Kₑ_iff _).1 hcb i)
  choose a ha using h
  have hu : b / D.extendScalars a ∈ D.Kₑ.map D.νₑ := (D.mem_map_νₑ_Kₑ_iff _).2 ha
  have hf : D.extendScalars a ∈
      D.Bₑ ⊓ D.scalarAction.toMonoidHom.eqLocus (MonoidHom.id D.Aₑ) := by
    refine ⟨?_, D.scalarAction_extendScalars a⟩
    have hbu : b / D.extendScalars a ∈ D.Bₑ := by
      obtain ⟨k, -, hk⟩ := hu
      exact ⟨k, hk⟩
    have := D.Bₑ.div_mem hb hbu
    rwa [div_div_cancel] at this
  have := Subgroup.mul_mem_sup hf hu
  rwa [mul_div_cancel] at this

/-- A multiplier whose coboundary is a unit multiplier times a chart multiplier lies in the
group generated by the conjugators keeping the twisted chart and the unit multipliers. -/
theorem mem_Bₑσ_sup_of_coboundary [Nonempty I] (c : ChartMultiplierConstraint) (b : D.Aₑ)
    (hb : b ∈ D.Bₑ) (u q : D.Aₑ) (hu : u ∈ D.Kₑ.map D.νₑ) (hq : q ∈ D.Qₑ c)
    (hbuq : D.coboundary b = u * q) : b ∈ D.Bₑσ c ⊔ D.Kₑ.map D.νₑ := by
  have hone : ∀ b' ∈ D.Bₑ, D.coboundary b' ∈ D.Kₑ.map D.νₑ →
      b' ∈ D.Bₑσ c ⊔ D.Kₑ.map D.νₑ := by
    intro b' hb' h
    have hle : D.Bₑ ⊓ D.scalarAction.toMonoidHom.eqLocus (MonoidHom.id D.Aₑ) ≤ D.Bₑσ c := by
      rw [D.Bₑσ_eq_sup c]
      exact le_sup_left
    exact sup_le_sup_right hle _ (D.mem_sup_of_coboundary_mem b' hb' h)
  cases c with
  | one =>
    have hq1 : q = 1 := Subgroup.mem_bot.1 hq.2
    rw [hq1, mul_one] at hbuq
    exact hone b hb (hbuq ▸ hu)
  | common =>
    obtain ⟨s, rfl⟩ := hq.2
    have hsH : s ∈ D.commonMultipliers := hq.1
    obtain ⟨i₀⟩ := ‹Nonempty I›
    have hsN : D.scalars₀ (D.commonNorm s) * D.scalarNorm u = 1 := by
      have h := D.scalarNorm_coboundary b
      rw [hbuq, map_mul, D.scalarNorm_scalarsₑ, mul_comm] at h
      exact h
    have hui := (D.mem_map_νₑ_Kₑ_iff u).1 hu i₀
    have hord := (D.relative i₀).extension.ord_norm_eq_zero (D.relative i₀).cyclic (u i₀) hui
    have hv1 : ValuativeRel.valuation (F i₀)
        (Algebra.norm (F i₀) ((u i₀ : (D.relative i₀).extension.L))) = 1 :=
      (ofInstances_ord_eq_zero_iff (Units.map (Algebra.norm (F i₀)) (u i₀)).ne_zero).mp
        hord
    have hc : algebraMap F₀ (F i₀) ((D.commonNorm s : F₀)) *
        Algebra.norm (F i₀) ((u i₀ : (D.relative i₀).extension.L)) = 1 :=
      congrArg Units.val (congrFun hsN i₀)
    have hv2 : ValuativeRel.valuation (F i₀) (algebraMap F₀ (F i₀) (D.commonNorm s : F₀)) = 1 := by
      have := congrArg (ValuativeRel.valuation (F i₀)) hc
      rwa [map_mul, hv1, mul_one, map_one] at this
    have hord0 : (LocalFieldData.ofInstances F₀).ord (D.commonNorm s : F₀) = 0 :=
      (ofInstances_ord_eq_zero_iff (D.commonNorm s).ne_zero).mpr
        (valuation_eq_one_of_ringHom (algebraMap F₀ (F i₀)) hv2)
    obtain ⟨s', hs', hs'N⟩ := D.exists_commonNorm_eq (D.commonNorm s) hord0
    have hN1 : Algebra.norm F₀ ((s / s' : D.extension.Lˣ) : D.extension.L) = 1 := by
      have h : D.commonNorm (s / s') = 1 := by rw [map_div, hs'N, div_self']
      exact congrArg Units.val h
    obtain ⟨y, hyH, hy⟩ := D.exists_div_eq_mem_commonMultipliers (s / s')
      (D.commonMultipliers.div_mem hsH (D.unitsOrdZero_le_commonMultipliers hs')) hN1
    have hyQ : D.scalarsₑ y ∈ D.Qₑ .common := ⟨hyH, y, rfl⟩
    have hb' : b * (D.scalarsₑ y)⁻¹ ∈ D.Bₑ := D.Bₑ.mul_mem hb (D.Bₑ.inv_mem hyH)
    have hcb' : D.coboundary (b * (D.scalarsₑ y)⁻¹) = u * D.scalarsₑ s' := by
      rw [map_mul, map_inv, hbuq, D.coboundary_apply (D.scalarsₑ y), D.scalarAction_scalarsₑ_eq,
        ← map_div, hy, map_div, inv_div, mul_assoc, mul_div_cancel]
    have hS' : D.scalarsₑ s' ∈ D.Kₑ.map D.νₑ :=
      (D.mem_map_νₑ_Kₑ_iff _).2 (D.scalarsₑ_mem_unitsOrdZero s' hs')
    have h1 := hone _ hb' (hcb' ▸ (D.Kₑ.map D.νₑ).mul_mem hu hS')
    have h2 : D.scalarsₑ y ∈ D.Bₑσ .common ⊔ D.Kₑ.map D.νₑ :=
      Subgroup.mem_sup_left (D.Qₑ_le_Bₑσ .common hyQ)
    have := (D.Bₑσ .common ⊔ D.Kₑ.map D.νₑ).mul_mem h1 h2
    rwa [inv_mul_cancel_right] at this

/-- If a spherical extension of a chart test does not vanish at a twisted conjugate of a chart
point, then the multiplier of the conjugator lies in the group generated by the conjugators
keeping the twisted chart and the unit multipliers. -/
theorem νₑ_mem_of_twistedConj_ne_zero [Nonempty I] (c : ChartMultiplierConstraint)
    (δ : D.Jₑ c) (φ : SchwartzBruhat (D.Jₑ c)) (Φ : SchwartzBruhat D.Pₑ)
    (hΦ : IsChartSphericalExtension (D.Jₑ c) D.Kₑ φ Φ) (g : D.Pₑ)
    (hg : Φ (twistedConj D.action.toMonoidHom g δ.val) ≠ 0) :
    D.νₑ g ∈ D.Bₑσ c ⊔ D.Kₑ.map D.νₑ := by
  have hmem := hΦ.support
    (show twistedConj D.action.toMonoidHom g δ.val ∈ Function.support (Φ : D.Pₑ → ℂ) from hg)
  obtain ⟨x, hx⟩ := Set.mem_iUnion.mp hmem
  obtain ⟨k₁, hk₁, k₂, hk₂, he⟩ := DoubleCoset.mem_doubleCoset.mp hx
  have hδQ : D.νₑ δ.val ∈ D.Qₑ c := ⟨⟨δ.val, rfl⟩, δ.property⟩
  have hxQ : D.νₑ x.val ∈ D.Qₑ c := ⟨⟨x.val, rfl⟩, x.property⟩
  apply D.mem_Bₑσ_sup_of_coboundary c (D.νₑ g) ⟨g, rfl⟩ (D.νₑ (k₁ * k₂))
    (D.νₑ x.val / D.νₑ δ.val) ⟨k₁ * k₂, D.Kₑ.mul_mem hk₁ hk₂, rfl⟩ ((D.Qₑ c).div_mem hxQ hδQ)
  have h := congrArg D.νₑ he
  change D.νₑ (g⁻¹ * δ.val * D.action g) = _ at h
  rw [map_mul, map_mul, map_inv, D.νₑ_action, map_mul, map_mul] at h
  rw [D.coboundary_apply, map_mul, mul_div_assoc', mul_right_comm (D.νₑ k₁), ← h,
    mul_right_comm _ (D.νₑ δ.val), mul_div_cancel_right, div_eq_inv_mul]

end SimilitudeChartDatum

end Langlands.BaseChange.Unitary
