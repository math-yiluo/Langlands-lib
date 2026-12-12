import Langlands.BaseChange.Unitary.CompletedUnramifiedFieldChart
import Langlands.BaseChange.Unitary.SimilitudeMultiplierHilbert90
import Langlands.BaseChange.Unitary.SimilitudeSplitCoefficients

/-! # The quadratic coefficients in the completed unramified field -/

noncomputable section

set_option autoImplicit false

open Topology ValuativeRel
open Langlands.LocalGalois.Separable.UnramifiedCompletion
open scoped WithZero

namespace Langlands.BaseChange.Unitary

variable {F : Type*} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (C : SimilitudeModel F n)
  (P : CompletedUnramifiedFieldChart F F)

/-- One of the two evaluations of the quadratic algebra over the completed field.
The other is obtained by conjugation. The flag records whether Frobenius exchanges them. -/
structure CompletedQuadraticCoefficientChart where
  coordinate : C.M →+* FractionRing (Integers F)
  continuous_coordinate : letI := P.embedding.isDomain; letI := P.embedding.isDVR
    letI := frobeniusCompletionTopology F
    Continuous coordinate
  map_scalar (x : F) : coordinate (C.scalar x) = P.embedding.fieldMap x
  exchanges : Bool
  map_frobenius (x : C.M) : fractionArithmeticFrobenius F (coordinate x) =
    coordinate (if exchanges then C.unitary.coefficientConjugation x else x)
  traceZero : C.Mˣ
  conjugate_traceZero : C.unitary.coefficientConjugation (traceZero : C.M) = -(traceZero : C.M)

namespace CompletedQuadraticCoefficientChart

omit [CharZero F] in
private theorem base_fixed (x : F) :
    fractionArithmeticFrobenius F (P.embedding.fieldMap x) = P.embedding.fieldMap x := by
  have h : (fractionArithmeticFrobenius F ^ Module.finrank F F) (P.embedding.fieldMap x) =
      P.embedding.fieldMap x := by
    have hmem : P.embedding.fieldMap x ∈ Set.range P.embedding.fieldMap := ⟨x, rfl⟩
    rw [← P.embedding.fixedField] at hmem
    exact hmem
  simpa only [Module.finrank_self, pow_one] using h

omit [CharZero F] in
private theorem nonempty_split (S : C.SplitCoefficients) :
    Nonempty (CompletedQuadraticCoefficientChart C P) := by
  let := P.embedding.isDomain
  let := P.embedding.isDVR
  let := frobeniusCompletionTopology F
  let j := P.embedding.fieldMap.comp ((RingHom.fst F F).comp S.ringEquiv.toRingHom)
  let t : (F × F)ˣ := Units.mkOfMulEqOne (1, -1) (1, -1) (by ext <;> simp)
  refine ⟨⟨j, P.embedding.isEmbedding.continuous.comp
    (continuous_fst.comp S.homeomorph.continuous), ?_, false, ?_,
    Units.map S.ringEquiv.symm.toMonoidHom t, ?_⟩⟩
  · intro x
    change P.embedding.fieldMap (S.ringEquiv (C.scalar x)).1 = _
    rw [S.scalar_apply]
  · intro x
    exact base_fixed P _
  · apply S.ringEquiv.injective
    change S.ringEquiv (C.unitary.coefficientConjugation (S.ringEquiv.symm (1, -1))) =
      S.ringEquiv (-(S.ringEquiv.symm (1, -1)))
    rw [S.conjugation_apply, map_neg, S.ringEquiv.apply_symm_apply]
    ext <;> simp

set_option maxHeartbeats 950000 in
private theorem nonempty_field (hd : letI := C.scalar.toAlgebra; Module.finrank F C.M = 2)
    (hfield : IsField C.M) : Nonempty (CompletedQuadraticCoefficientChart C P) := by
  classical
  have hW : Nonempty C.unitary.W := by
    by_contra h
    apply (zero_ne_one : (0 : F) ≠ 1)
    apply C.scalar_closedEmbedding.injective
    exact funext fun w => (h ⟨w⟩).elim
  let w := hW.some
  have hw : C.unitary.bar w = w := by
    by_contra h
    exact ((C.nonempty_splitCoefficients_iff.mp ⟨C.splitCoefficients w h⟩) hfield).elim
  let ev : C.M ≃+* C.unitary.B w := RingEquiv.ofBijective (Pi.evalRingHom C.unitary.B w) ⟨by
    intro x y he
    funext k
    have hk : k = w := (C.eq_or_eq_bar w k).elim id (·.trans hw)
    subst k
    exact he, RingHomSurjective.is_surjective⟩
  have he (x : C.M) : ev x = x w := rfl
  let c := C.unitary.fixedConj w hw
  have hconj (x : C.M) : ev (C.unitary.coefficientConjugation x) = c (ev x) :=
    C.unitary.coefficientConjugation_apply_of_fixed x w hw
  let f := ev.toRingHom.comp C.scalar
  have hfcont : Continuous f := (continuous_apply w).comp C.scalar_closedEmbedding.continuous
  let : Algebra F C.M := C.scalar.toAlgebra
  let : Algebra F (C.unitary.B w) := f.toAlgebra
  let e : C.M ≃ₐ[F] C.unitary.B w := { ev with commutes' := fun _ => rfl }
  have hd' : Module.finrank F (C.unitary.B w) = 2 := e.toLinearEquiv.finrank_eq.symm.trans hd
  let : FiniteDimensional F (C.unitary.B w) := Module.finite_of_finrank_eq_succ hd'
  obtain ⟨h2, π, hπ⟩ := C.unitary.unramified w hw
  have hc := C.unitary.continuous_fixedConj w hw
  let T := fixedFieldLocalData c hc ⟨π, hπ⟩
  let _ : TopologicalSpace (fixedField c) := T.topology
  let _ : ValuativeRel (fixedField c) := T.valuativeRel
  let _ : IsNonarchimedeanLocalField (fixedField c) := T.localField
  have hemb := fixedFieldLocalData_isEmbedding c hc ⟨π, hπ⟩
  let f₀ : F →+* fixedField c := f.codRestrict _ (fun x => C.fixedConj_scalar w hw x)
  have hs (k : fixedField c) : ∃ s : F, C.scalar s = Pi.single w (k : C.unitary.B w) :=
    C.exists_scalar_eq_single w hw k k.property
  choose s hs using hs
  have hfs (k : fixedField c) : f₀ (s k) = k := by
    apply Subtype.ext
    change C.scalar (s k) w = k
    rw [hs, Pi.single_eq_same]
  let ψ := RingEquiv.ofBijective f₀ ⟨f₀.injective, fun k => ⟨s k, hfs k⟩⟩
  have hψ : Continuous ψ := hemb.continuous_iff.mpr hfcont
  have hscont : Continuous s := C.scalar_closedEmbedding.isEmbedding.continuous_iff.mpr (by
    change Continuous (C.scalar ∘ s)
    rw [show (C.scalar ∘ s) = fun k : fixedField c => Pi.single w (k : C.unitary.B w) from funext hs]
    exact (continuous_single w).comp hemb.continuous)
  have hψ' : Continuous ψ.symm := by
    have hinv (k : fixedField c) : ψ.symm k = s k := ψ.injective
      ((ψ.apply_symm_apply k).trans (hfs k).symm)
    rw [show (ψ.symm : fixedField c → F) = s from funext hinv]
    exact hscont
  have hval (x : F) : (LocalFieldData.ofInstances (C.unitary.B w)).discreteValuation
        (algebraMap F (C.unitary.B w) x) = (LocalFieldData.ofInstances F).discreteValuation x := by
    have hmap := LocalField.normalizedMultiplicativeValuation_map ψ hψ hψ' x
    have hK := congrArg (fun v : Valuation (fixedField c) ℤᵐ⁰ => v (ψ x))
      (fixedFieldLocalData_discreteValuation c hc ⟨π, hπ⟩)
    exact hK.symm.trans hmap
  obtain ⟨Q⟩ := CompletedUnramifiedFieldChart.nonempty_of_unramified
    F (C.unitary.B w) hfcont hval
  let cAlg : C.unitary.B w ≃ₐ[F] C.unitary.B w :=
    AlgEquiv.ofRingEquiv (f := c) fun x => C.fixedConj_scalar w hw x
  have hcNe : cAlg ≠ 1 := by
    intro h
    let eqv : C.unitary.B w ≃ₐ[fixedField c] fixedField c := {
      toFun := fun x => ⟨x, DFunLike.congr_fun h x⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
    have heq := eqv.toLinearEquiv.finrank_eq
    rw [h2, Module.finrank_self] at heq
    omega
  have hQc : Q.arithmetic = cAlg := by
    obtain ⟨j, hj⟩ := Q.powers_arithmetic cAlg
    have ho : orderOf Q.arithmetic = 2 := Q.order_arithmetic.trans hd'
    have hp : Q.arithmetic ^ (j % 2) = cAlg := by
      rw [← hj, ← ho, pow_mod_orderOf]
    have h1 : j % 2 = 1 := by
      by_contra h
      have hz : j % 2 = 0 := by omega
      rw [hz, pow_zero] at hp
      exact hcNe hp.symm
    rwa [h1, pow_one] at hp
  obtain ⟨b, hb⟩ : ∃ b, c b ≠ b := by
    by_contra! h
    exact hcNe (AlgEquiv.ext h)
  have hc₂ (x : C.unitary.B w) : c (c x) = x := by
    obtain ⟨y, rfl⟩ := ev.surjective x
    rw [← hconj, ← hconj, C.coefficientConjugation_involutive]
  let t : (C.unitary.B w)ˣ := Units.mk0 (b - c b) (sub_ne_zero.mpr hb.symm)
  let := P.embedding.isDomain
  let := P.embedding.isDVR
  let := frobeniusCompletionTopology F
  refine ⟨⟨Q.embedding.fieldMap.comp ev.toRingHom,
    Q.embedding.isEmbedding.continuous.comp (continuous_apply w), ?_, true, ?_,
    Units.map ev.symm.toMonoidHom t, ?_⟩⟩
  · intro x
    exact DFunLike.congr_fun (Q.base_map_eq P) x
  · intro x
    change fractionArithmeticFrobenius F (Q.embedding.fieldMap (ev x)) =
      Q.embedding.fieldMap (ev (C.unitary.coefficientConjugation x))
    rw [Q.embedding.map_frobenius, hconj]
    exact congrArg Q.embedding.fieldMap (DFunLike.congr_fun hQc (ev x))
  · apply ev.injective
    rw [map_neg, hconj]
    change c (ev (ev.symm (b - c b))) = -(ev (ev.symm (b - c b)))
    rw [ev.apply_symm_apply, map_sub, hc₂, neg_sub]

/-- The split and field quadratic coefficient algebras both admit the completed chart. -/
theorem nonempty (hd : letI := C.scalar.toAlgebra; Module.finrank F C.M = 2) :
    Nonempty (CompletedQuadraticCoefficientChart C P) := by
  classical
  by_cases h : IsField C.M
  · exact nonempty_field C P hd h
  · obtain ⟨S⟩ := C.nonempty_splitCoefficients_iff.mpr h
    exact nonempty_split C P S

end CompletedQuadraticCoefficientChart

end Langlands.BaseChange.Unitary
