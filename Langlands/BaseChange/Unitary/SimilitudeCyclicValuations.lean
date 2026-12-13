import Langlands.BaseChange.Unitary.PrincipalSeriesNormCharacters
import Langlands.BaseChange.Unitary.SimilitudeTorusDiagonalUnits
import Langlands.BaseChange.Unitary.SimilitudeMultiplierHilbert90
import Langlands.BaseChange.Unitary.SimilitudeSortedCartan
import Langlands.BaseChange.Unitary.SimilitudeChartFixedMultipliers
import Langlands.BaseChange.Unitary.SimilitudeTorusLattice

/-! # Cyclic valuation coordinates of the similitude torus -/

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

namespace SimilitudeModel

variable {S : Type*} [CommRing S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel S n)

/-- Positions preceding their partners on the antidiagonal. -/
abbrev LeadingPositions (n : ℕ) := {i : Fin n // i < i.rev}

/-- Every coefficient norm is the scalar image of a unit. -/
theorem exists_scalar_coefficientNorm (m : C.Mˣ) :
    ∃ s : Sˣ, (m : C.M) * C.unitary.coefficientConjugation m = C.scalar s := by
  have h (x : C.Mˣ) : ∃ t, C.scalar t = (C.coefficientNorm x : C.M) := by
    apply (C.fixedCoefficients _).mp
    change C.unitary.coefficientConjugation ((x : C.M) * C.unitary.coefficientConjugation x) =
      (x : C.M) * C.unitary.coefficientConjugation x
    rw [map_mul, C.coefficientConjugation_involutive, mul_comm]
  obtain ⟨a, ha⟩ := h m
  obtain ⟨b, hb⟩ := h m⁻¹
  have hab : a * b = 1 := C.scalar_closedEmbedding.injective (by
    rw [map_mul, map_one, ha, hb, map_inv, Units.mul_inv])
  exact ⟨⟨a, b, hab, (mul_comm b a).trans hab⟩, ha.symm⟩

/-- Prescribe the multiplier and the middle coefficient, when there is one. -/
theorem exists_torus_middle (s : Sˣ) (m : C.Mˣ)
    (hm : ∀ i : Fin n, i.rev = i → (m : C.M) * C.unitary.coefficientConjugation m = C.scalar s) :
    ∃ t : C.T, C.multiplier t.val = s ∧ ∀ i : Fin n, i.rev = i → C.torusDiagonal t i = m := by
  let u := Units.map C.scalar.toMonoidHom s
  let d (i : Fin n) : C.Mˣ := if i < i.rev then u else if i.rev = i then m else 1
  have hd (i : Fin n) : (d i : C.M) * C.unitary.coefficientConjugation (d i.rev) = C.scalar s := by
    rcases lt_trichotomy i i.rev with hi | hi | hi
    · simp only [d, Fin.rev_rev, ite_eq_left hi, ite_eq_right hi.ne, ite_eq_right (not_lt.mpr hi.le),
        Units.val_one, map_one, mul_one]
      rfl
    · rw [← hi]
      have he : d i = m := by simp [d, ← hi]
      rw [he]
      exact hm i hi.symm
    · simp only [d, Fin.rev_rev, ite_eq_left hi, ite_eq_right hi.ne, ite_eq_right (not_lt.mpr hi.le),
        Units.val_one, one_mul]
      exact C.coefficientConjugation_scalar _
  refine ⟨C.ofTorusDiagonal d s hd, rfl, fun i hi => ?_⟩
  rw [C.torusDiagonal_ofTorusDiagonal]
  simp [d, hi]


/-- Changing only the leading coordinates leaves the multiplier and middle orders intact. -/
theorem exists_leading_orders (t : C.T) (k : C.unitary.W × LeadingPositions n → ℤ) :
    ∃ y : C.T, C.multiplier y.val = C.multiplier t.val ∧
      (∀ i : Fin n, i.rev = i → ∀ w, C.diagonalOrd y w i = C.diagonalOrd t w i) ∧
      ∀ p : C.unitary.W × LeadingPositions n, C.diagonalOrd y p.1 p.2 = k p := by
  let a (w : C.unitary.W) (i : Fin n) :=
    if h : i < i.rev then k (w, ⟨i, h⟩) - C.diagonalOrd t w i else 0
  refine ⟨C.latticePoint a * t, ?_, ?_, ?_⟩
  · rw [Subgroup.coe_mul, map_mul, show C.multiplier (C.latticePoint a).val = 1 from rfl, one_mul]
  · intro i hi w
    rw [C.diagonalOrd_mul_apply, C.diagonalOrd_latticePoint, hi]
    simp [a, hi]
  · rintro ⟨w, i, hi⟩
    rw [C.diagonalOrd_mul_apply, C.diagonalOrd_latticePoint]
    simp [a, hi, not_lt.mpr hi.le]

variable [IsTopologicalRing S] [T2Space S] [NeZero n]

/-- Complete the leading orders with coordinates determining the multiplier orders
and any middle orders. -/
theorem hasCyclicValuations_of_aux {I : Type*} {σ : MulAut C.T}
    (hσ : ∀ w, ∃ z, ∀ t i, C.diagonalOrd (σ t) w i = C.diagonalOrd t z i)
    (v : C.T → I → ℤ) (hmul : ∀ a b i, v (a * b) i = v a i + v b i)
    (hs : ∀ i, ∃ j, ∀ a, v (σ a) i = v a j) (hv : Function.Surjective v)
    (hfix : ∀ t y : C.T, C.multiplier y.val = C.multiplier t.val →
      (∀ i : Fin n, i.rev = i → ∀ w, C.diagonalOrd y w i = C.diagonalOrd t w i) → v y = v t)
    (hlevel : ∀ t : C.T, t.val ∈ C.K.subgroup → ∀ i, v t i = 0)
    (hzero : ∀ t : C.T, (∀ i, v t i = 0) →
      (∀ i : Fin n, i.rev = i → ∀ w, C.diagonalOrd t w i = 0) ∧
      ∀ w, (C.unitary.localData w).ord (C.scalar (C.multiplier t.val : S) w) = 0) :
    HasCyclicValuations σ C.principalSeriesBorel.torusLevel.subgroup
      ((C.unitary.W × LeadingPositions n) ⊕ I) := by
  refine ⟨fun t => Sum.elim (fun p => C.diagonalOrd t p.1 p.2) (v t), ?_, ?_, ?_, ?_⟩
  · rintro a b (p|i)
    · exact C.diagonalOrd_mul_apply a b _ _
    · exact hmul a b i
  · intro t
    constructor
    · rintro ht (p|i)
      · exact (C.mem_K_iff_diagonalOrd t).mp ht _ _
      · exact hlevel t ht i
    intro ht
    obtain ⟨hm, hz⟩ := hzero t (fun i => ht (.inr i))
    apply (C.mem_K_iff_diagonalOrd t).mpr
    intro w i
    rcases lt_trichotomy i i.rev with hi | hi | hi
    · exact ht (.inl (w, ⟨i, hi⟩))
    · exact hm i hi.symm w
    · have hrev : C.diagonalOrd t (C.unitary.bar w) i.rev = 0 :=
        ht (.inl (C.unitary.bar w, ⟨i.rev, by rwa [Fin.rev_rev]⟩))
      simpa only [hrev, add_zero, hz] using C.diagonalOrd_add_diagonalOrd_bar_rev t w i
  · intro k
    obtain ⟨t, ht⟩ := hv (k ∘ Sum.inr)
    obtain ⟨y, hy, hm, hk⟩ := C.exists_leading_orders t (k ∘ Sum.inl)
    refine ⟨y, funext fun p => ?_⟩
    cases p with
    | inl p => exact hk p
    | inr i => exact congrFun ((hfix t y hy hm).trans ht) i
  · rintro (⟨w,i⟩|j)
    · obtain ⟨z, hz⟩ := hσ w
      exact ⟨.inl (z,i), fun a => hz a i⟩
    · obtain ⟨k, hk⟩ := hs j
      exact ⟨.inr k, hk⟩

/-- If there is a middle position its orders can be chosen independently. -/
theorem hasCyclicValuations_of_middle {σ : MulAut C.T}
    (hσ : ∀ w, ∃ z, ∀ t i, C.diagonalOrd (σ t) w i = C.diagonalOrd t z i)
    (i : Fin n) (hi : i.rev = i) :
    HasCyclicValuations σ C.principalSeriesBorel.torusLevel.subgroup
      ((C.unitary.W × LeadingPositions n) ⊕ C.unitary.W) := by
  refine C.hasCyclicValuations_of_aux hσ (fun t w => C.diagonalOrd t w i)
    (fun a b w => C.diagonalOrd_mul_apply a b w i) ?_ ?_ ?_ ?_ ?_
  · intro w
    obtain ⟨z, hz⟩ := hσ w
    exact ⟨z, fun a => hz a i⟩
  · intro k
    let a := C.uniformizerPowers (fun w _ => k w)
    let m : C.Mˣ := MulEquiv.piUnits.symm fun w => a w i
    obtain ⟨s, hs⟩ := C.exists_scalar_coefficientNorm m
    obtain ⟨t, -, ht⟩ := C.exists_torus_middle s m (fun _ _ => hs)
    refine ⟨t, funext fun w => ?_⟩
    change (C.unitary.localData w).ord ((C.torusDiagonal t i : C.M) w) = k w
    rw [ht i hi]
    exact C.ord_uniformizerPowers (fun w _ => k w) w i
  · exact fun _ _ _ h => funext (h i hi)
  · exact fun t ht w => (C.mem_K_iff_diagonalOrd t).mp ht w i
  · intro t h
    constructor
    · intro j hj w
      have he : j = i := by
        have ha := Fin.val_rev i
        have hb := Fin.val_rev j
        rw [hi] at ha
        rw [hj] at hb
        omega
      exact he ▸ h w
    · intro w
      rw [← C.diagonalOrd_add_diagonalOrd_bar_rev t w i, hi, h w, h, add_zero]

end SimilitudeModel

namespace UnramifiedSimilitudeDatum

open SimilitudeModel

variable {F : Type*} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
  [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n] (D : UnramifiedSimilitudeDatum F n)

omit [NeZero n] in
/-- The coefficient automorphism moves normalized orders by a change of component. -/
theorem exists_ord_coefficientAction (w : D.upper.unitary.W) :
    ∃ z, ∀ x : D.upper.M,
      (D.upper.unitary.localData w).ord (D.coefficientAction x w) =
        (D.upper.unitary.localData z).ord (x z) := by
  classical
  obtain ⟨z, g, hg⟩ := LocalFieldRingHom.exists_eq_comp_eval
    ((Pi.evalRingHom D.upper.unitary.B w).comp D.coefficientAction.toRingHom)
  have he (x : D.upper.M) : D.coefficientAction x w = g (x z) := hg x
  have hsurj : Function.Surjective g := by
    intro y
    obtain ⟨x, hx⟩ := D.coefficientAction.surjective (Pi.single w y)
    exact ⟨x z, by rw [← he, hx, Pi.single_eq_same]⟩
  let e := RingEquiv.ofBijective g ⟨g.injective, hsurj⟩
  refine ⟨z, fun x => ?_⟩
  rw [he]
  change (D.upper.unitary.localData w).ord (e (x z)) = _
  unfold LocalFieldData.ord LocalFieldData.discreteValuation
  rw [Langlands.LocalField.normalizedMultiplicativeValuation_map e
    (LocalFieldRingHom.continuous_ringHom e.toRingHom)
    (LocalFieldRingHom.continuous_ringHom e.symm.toRingHom)]

theorem exists_diagonalOrd_torusAutomorphism (w : D.upper.unitary.W) :
    ∃ z, ∀ t : D.upper.T, ∀ i,
      D.upper.diagonalOrd (D.cyclicBorelAction.torusAutomorphism t) w i =
        D.upper.diagonalOrd t z i := by
  obtain ⟨z, hz⟩ := D.exists_ord_coefficientAction w
  exact ⟨z, fun t i => hz (D.upper.linearMatrix t.val i i)⟩

omit [NeZero n] in
theorem upper_scalar_ord_zero_iff (s : D.extension.Lˣ) :
    D.extension.HasConstantOrd s 0 ↔
      ∀ w, (D.upper.unitary.localData w).ord (D.upper.scalar (s : D.extension.L) w) = 0 := by
  rw [D.extension.ord_eq_zero_iff_hasCompactPowers, ← D.upper.hasCompactPowers_scalar_iff,
    ← D.upper.hasCompactPowers_scalar_iff, D.upper.hasCompactPowers_iff,
    D.upper.hasCompactPowers_iff, ← forall_and]
  refine forall_congr' fun w => (ord_eq_zero_iff_of_mul_eq_one _ ?_).symm
  rw [← Pi.mul_apply, ← map_mul, Units.mul_inv, map_one, Pi.one_apply]

/-- In even rank the extra coordinates are the orders of the multiplier. -/
theorem hasCyclicValuations_of_no_middle (hn : ¬ ∃ i : Fin n, i.rev = i) :
    HasCyclicValuations D.cyclicBorelAction.torusAutomorphism
      D.upper.principalSeriesBorel.torusLevel.subgroup
      ((D.upper.unitary.W × LeadingPositions n) ⊕ D.extension.I) := by
  let v (t : D.upper.T) (j : D.extension.I) :=
    (D.extension.localData j).ord ((D.upper.multiplier t.val : D.extension.L) j)
  refine D.upper.hasCyclicValuations_of_aux D.exists_diagonalOrd_torusAutomorphism v
    ?_ ?_ ?_ ?_ ?_ ?_
  · intro a b i
    unfold v
    rw [Subgroup.coe_mul, map_mul, D.extension.ord_units_mul_apply]
  · intro i
    obtain ⟨π, g, hgc, hg⟩ := D.extension.exists_equiv_apply D.generator
    exact ⟨π i, fun a => UnramifiedEtaleCoordinates.ord_map_apply D.generator π g hgc hg
      (D.upper.multiplier a.val) i⟩
  · intro k
    obtain ⟨ϖ, hϖ0, hϖ⟩ := (LocalFieldData.ofInstances F).ord_surjective_nonzero 1
    let u : Fˣ := Units.mk0 ϖ hϖ0
    let s := D.extension.powUnitsHom u (Multiplicative.ofAdd k)
    obtain ⟨t, ht, -⟩ := D.upper.exists_torus_middle s 1 (fun i hi => (hn ⟨i, hi⟩).elim)
    refine ⟨t, funext fun j => ?_⟩
    unfold v
    rw [ht]
    exact UnramifiedEtaleCoordinates.ord_powUnitsHom (E := D.extension) (ϖ := u) hϖ
      (Multiplicative.ofAdd k) j
  · intro t y he _
    unfold v
    rw [he]
  · intro t ht
    apply (D.upper_scalar_ord_zero_iff _).mpr
    intro w
    have hz := (D.upper.mem_K_iff_diagonalOrd t).mp ht
    rw [← D.upper.diagonalOrd_add_diagonalOrd_bar_rev t w 0, hz, hz, add_zero]
  · exact fun t ht => ⟨fun i hi => (hn ⟨i, hi⟩).elim, (D.upper_scalar_ord_zero_iff _).mp ht⟩

/-- Every invariant unramified character of the upper torus descends along the norm. -/
theorem exists_pullback_of_invariant (T₀ : PrincipalSeries.TorusCoordinates D.base.principalSeriesBorel)
    (η : D.upper.principalSeriesBorel.UnramifiedCharacter)
    (hη : η.toMonoidHom.comp D.cyclicBorelAction.torusAutomorphism.toMonoidHom = η.toMonoidHom) :
    ∃ χ, D.normComparison.pullback χ = η := by
  by_cases hn : ∃ i : Fin n, i.rev = i
  · obtain ⟨i, hi⟩ := hn
    exact D.exists_pullback_of_cyclicValuations T₀
      (D.upper.hasCyclicValuations_of_middle D.exists_diagonalOrd_torusAutomorphism i hi) η hη
  exact D.exists_pullback_of_cyclicValuations T₀ (D.hasCyclicValuations_of_no_middle hn) η hη

end UnramifiedSimilitudeDatum

end Langlands.BaseChange.Unitary
