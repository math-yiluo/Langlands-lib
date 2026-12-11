import Langlands.BaseChange.Unitary.CompletedBaseField
import Langlands.BaseChange.Unitary.SimilitudeSplitCoefficients
import Langlands.BaseChange.Unitary.SimilitudeSplitLevel
import Langlands.LocalField.ContinuousIntegerTransport
import Langlands.AllField.HarmonicAnalysis.Conductor

/-! # Coefficients of a unitary similitude model in the quadratic field case -/

noncomputable section

set_option autoImplicit false

open IsLocalRing ValuativeRel Topology
open scoped WithZero
open Langlands.LocalGalois Langlands.LocalGalois.Separable Langlands.LocalField
open Langlands.LocalGalois.Separable.UnramifiedCompletion

namespace Langlands.BaseChange.Unitary

namespace SimilitudeModel

section Index

variable {S : Type*} [Field S] [TopologicalSpace S] {n : ℕ} (C : SimilitudeModel S n)

/-- If the coefficient algebra is a field, its index set consists of a single index, fixed by
the involution. -/
theorem exists_fixedIndex_of_isField (hC : IsField C.M) :
    ∃ w0 : C.unitary.W, C.unitary.bar w0 = w0 ∧ ∀ k, k = w0 := by
  have hne : Nonempty C.unitary.W := by
    by_contra h
    obtain ⟨x, y, hxy⟩ := hC.exists_pair_ne
    exact hxy (funext fun w => (h ⟨w⟩).elim)
  obtain ⟨w0⟩ := hne
  have hbar : C.unitary.bar w0 = w0 := by
    by_contra h
    exact (C.nonempty_splitCoefficients_iff.mp ⟨C.splitCoefficients w0 h⟩) hC
  refine ⟨w0, hbar, fun k => ?_⟩
  rcases C.eq_or_eq_bar w0 k with h | h
  · exact h
  · exact h.trans hbar

/-- The conjugation at a fixed index is the component of the coefficient conjugation. -/
theorem fixedConj_apply_eval (w0 : C.unitary.W) (hbar : C.unitary.bar w0 = w0) (y : C.M) :
    C.unitary.fixedConj w0 hbar (y w0) = C.unitary.coefficientConjugation y w0 := by
  have key : ∀ {a b : C.unitary.W} (h : a = b), RingEquiv.cast h (y a) = y b := by
    intro a b h
    subst h
    rfl
  change C.unitary.c w0 (RingEquiv.cast hbar.symm (y w0)) =
    C.unitary.c w0 (y (C.unitary.bar w0))
  rw [key]

/-- With a single index, an element of the coefficient algebra is its component. -/
theorem eq_of_eval_eq (w0 : C.unitary.W) (hall : ∀ k, k = w0) {y y' : C.M}
    (h : y w0 = y' w0) : y = y' := by
  funext k
  rw [hall k]
  exact h

/-- With a single fixed index, the fixed field of its conjugation is the image of the
scalars. -/
theorem mem_fixedField_iff (w0 : C.unitary.W) (hbar : C.unitary.bar w0 = w0)
    (hall : ∀ k, k = w0) (z : C.unitary.B w0) :
    z ∈ fixedField (C.unitary.fixedConj w0 hbar) ↔ ∃ a : S, C.scalar a w0 = z := by
  classical
  let y : C.M := Pi.single w0 z
  have hy : y w0 = z := Pi.single_eq_same w0 z
  change C.unitary.fixedConj w0 hbar z = z ↔ _
  rw [← hy, C.fixedConj_apply_eval w0 hbar]
  constructor
  · intro h
    obtain ⟨a, ha⟩ := (C.fixedCoefficients y).mp (C.eq_of_eval_eq w0 hall h)
    exact ⟨a, congrFun ha w0⟩
  · rintro ⟨a, ha⟩
    have hya : C.scalar a = y := C.eq_of_eval_eq w0 hall ha
    rw [← hya]
    exact congrFun ((C.fixedCoefficients (C.scalar a)).mpr ⟨a, rfl⟩) w0

end Index

section Local

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]

private local instance : NontriviallyNormedField F := localNormedField F
private local instance : IsUltrametricDist F := localNormedField_ultrametric F
private local instance : CompleteSpace F := localNormedField_complete F

variable {n : ℕ}

omit [CharZero F] in
/-- At a single fixed index, the scalars preserve the normalized discrete valuation. -/
theorem discreteValuation_scalar (C : SimilitudeModel F n) (w0 : C.unitary.W)
    (hbar : C.unitary.bar w0 = w0) (hall : ∀ k, k = w0) (x : F) :
    (C.unitary.localData w0).discreteValuation (C.scalar x w0) =
      (LocalFieldData.ofInstances F).discreteValuation x := by
  let TB := C.unitary.localData w0
  let TF := LocalFieldData.ofInstances F
  let s0 : F →+* C.unitary.B w0 := (Pi.evalRingHom _ w0).comp C.scalar
  have hs0 : @Continuous F _ TF.topology TB.topology s0 :=
    (continuous_apply w0).comp C.scalar_closedEmbedding.continuous
  have hint (x : F) : s0 x ∈ TB.Integers ↔ x ∈ TF.Integers := by
    constructor
    · intro hx
      have h1 : HasCompactPowers (C.scalar x) := by
        rw [HasCompactPowers.pi_iff]
        intro k
        rw [hall k]
        exact (HasCompactPowers.iff_mem_integers TB _).mpr hx
      obtain ⟨K, hK, hxK⟩ := h1
      refine (HasCompactPowers.iff_mem_integers TF x).mp
        ⟨C.scalar ⁻¹' K, C.scalar_closedEmbedding.isCompact_preimage hK, fun k => ?_⟩
      change C.scalar (x ^ k) ∈ K
      rw [map_pow]
      exact hxK k
    · intro hx
      exact LocalFieldData.map_mem_integers_of_continuous TF TB s0 hs0 hx
  have hle (x : F) : TB.discreteValuation.comap s0 x ≤ 1 ↔ TF.discreteValuation x ≤ 1 := by
    rw [Valuation.comap_apply, ← TB.mem_integers_iff_discreteValuation_le_one,
      ← TF.mem_integers_iff_discreteValuation_le_one]
    exact hint x
  obtain ⟨⟨π, hπmem⟩, hπ⟩ := (C.unitary.unramified w0 hbar).2
  obtain ⟨a, ha⟩ := (C.mem_fixedField_iff w0 hbar hall π).mp hπmem
  have hsurj : Function.Surjective (TB.discreteValuation.comap s0) := by
    apply discreteValuation_surjective_of_uniformizer (π := a)
    rw [Valuation.comap_apply]
    change TB.discreteValuation (C.scalar a w0) = _
    rw [ha]
    exact hπ
  have heq := valuation_eq_of_isEquiv_of_surjective (Valuation.isEquiv_of_val_le_one hle) hsurj
    TF.discreteValuation_surjective
  exact DFunLike.congr_fun heq x

/-- In the field case, the coefficient algebra of a similitude model embeds in the fraction
field of the completed maximal unramified integers, extending the completed base field map,
intertwining coefficient conjugation with arithmetic Frobenius, detecting integrality, as a
topological embedding, with image the fixed field of the square of Frobenius. -/
theorem exists_fieldCoefficientEmbedding [IsDomain (Integers F)]
    [IsDiscreteValuationRing (Integers F)] (C : SimilitudeModel F n) (hC : IsField C.M) :
    ∃ ι : C.M →+* FractionRing (Integers F),
      (∀ s, ι (C.scalar s) = completedBaseFieldMap F s) ∧
      (∀ x, fractionArithmeticFrobenius F (ι x) = ι (C.unitary.coefficientConjugation x)) ∧
      (∀ x, ι x ∈ Set.range (algebraMap (Integers F) (FractionRing (Integers F))) ↔
        ∀ w, x w ∈ (C.unitary.localData w).Integers) ∧
      (letI := frobeniusCompletionTopology F; IsEmbedding ι) ∧
      {y | (fractionArithmeticFrobenius F ^ 2) y = y} = Set.range ι := by
  classical
  obtain ⟨w0, hbar, hall⟩ := C.exists_fixedIndex_of_isField hC
  let s0 : F →+* C.unitary.B w0 := (Pi.evalRingHom _ w0).comp C.scalar
  let : Algebra F (C.unitary.B w0) := s0.toAlgebra
  have hs0 : Continuous (algebraMap F (C.unitary.B w0)) :=
    (continuous_apply w0).comp C.scalar_closedEmbedding.continuous
  have hfix (a : F) : C.scalar a w0 ∈ fixedField (C.unitary.fixedConj w0 hbar) :=
    (C.mem_fixedField_iff w0 hbar hall _).mpr ⟨a, rfl⟩
  let i : F ≃+* fixedField (C.unitary.fixedConj w0 hbar) :=
    RingEquiv.ofBijective (s0.codRestrict _ hfix)
      ⟨fun a b h => s0.injective (congrArg Subtype.val h), fun z => by
        obtain ⟨a, ha⟩ := (C.mem_fixedField_iff w0 hbar hall z).mp z.property
        exact ⟨a, Subtype.ext ha⟩⟩
  have hdeg : Module.finrank F (C.unitary.B w0) = 2 := by
    rw [Algebra.finrank_eq_of_equiv_equiv i (RingEquiv.refl _) (RingHom.ext fun _ => rfl)]
    exact (C.unitary.unramified w0 hbar).1
  have : FiniteDimensional F (C.unitary.B w0) := Module.finite_of_finrank_pos (by omega)
  have hval (x : F) : (LocalFieldData.ofInstances (C.unitary.B w0)).discreteValuation
      (algebraMap F (C.unitary.B w0) x) = (LocalFieldData.ofInstances F).discreteValuation x :=
    C.discreteValuation_scalar F w0 hbar hall x
  obtain ⟨c, T, hgen, hT⟩ :=
    exists_linearFrobeniusFieldEmbedding F (C.unitary.B w0) hs0 hval 2 two_pos hdeg
  -- The conjugation is the generator `c`.
  let c0 : C.unitary.B w0 ≃ₐ[F] C.unitary.B w0 :=
    AlgEquiv.ofRingEquiv (f := C.unitary.fixedConj w0 hbar) fun a => hfix a
  have hc2 (y : C.unitary.B w0) : c (c y) = y := by
    apply T.fieldMap.injective
    have hy : T.fieldMap y ∈ {x | (fractionArithmeticFrobenius F ^ 2) x = x} := by
      rw [T.fixedField]
      exact Set.mem_range_self y
    change T.fieldMap (c.toRingEquiv (c.toRingEquiv y)) = _
    rw [← T.map_frobenius, ← T.map_frobenius]
    exact hy
  have hcc : c ^ 2 = 1 := AlgEquiv.ext fun y => hc2 y
  have hc0 : c0 = c := by
    obtain ⟨r, hr⟩ := hgen c0
    obtain ⟨q, rfl | rfl⟩ := Nat.even_or_odd' r
    · exfalso
      rw [pow_mul, hcc, one_pow] at hr
      have hsurj : Function.Surjective (Algebra.linearMap F (C.unitary.B w0)) := by
        intro z
        have hz : z ∈ fixedField (C.unitary.fixedConj w0 hbar) := by
          change c0 z = z
          rw [← hr]
          rfl
        obtain ⟨a, ha⟩ := (C.mem_fixedField_iff w0 hbar hall z).mp hz
        exact ⟨a, ha⟩
      have hle := LinearMap.finrank_range_le (Algebra.linearMap F (C.unitary.B w0))
      rw [LinearMap.range_eq_top.mpr hsurj, finrank_top, Module.finrank_self, hdeg] at hle
      omega
    · rw [pow_succ, pow_mul, hcc, one_pow, one_mul] at hr
      exact hr.symm
  have hconj (y : C.M) : c (y w0) = C.unitary.coefficientConjugation y w0 := by
    rw [← C.fixedConj_apply_eval w0 hbar, ← hc0]
    rfl
  let ι : C.M →+* FractionRing (Integers F) := T.fieldMap.comp (Pi.evalRingHom _ w0)
  have hevalSurj : Function.Surjective (fun y : C.M => y w0) := fun z =>
    ⟨Pi.single w0 z, Pi.single_eq_same w0 z⟩
  refine ⟨ι, fun s => ?_, fun y => ?_, fun y => ?_, ?_, ?_⟩
  · exact FrobeniusFieldEmbedding.fieldMap_algebraMap F T hT s
  · change fractionArithmeticFrobenius F (T.fieldMap (y w0)) =
      T.fieldMap (C.unitary.coefficientConjugation y w0)
    rw [T.map_frobenius]
    exact congrArg T.fieldMap (hconj y)
  · change T.fieldMap (y w0) ∈ _ ↔ _
    rw [T.mem_integers_iff]
    constructor
    · intro h w
      rw [hall w]
      exact h
    · intro h
      exact h w0
  · let : Unique C.unitary.W := ⟨⟨w0⟩, hall⟩
    let := frobeniusCompletionTopology F
    exact T.isEmbedding.comp (Homeomorph.piUnique (fun w => C.unitary.B w)).isEmbedding
  · rw [T.fixedField]
    exact (hevalSurj.range_comp T.fieldMap).symm

end Local

end SimilitudeModel

end Langlands.BaseChange.Unitary
