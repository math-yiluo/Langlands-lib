import Langlands.BaseChange.Unitary.FrobeniusCompletionEmbedding
import Mathlib.GroupTheory.SpecificGroups.Cyclic.Subgroup

/-! # Finite unramified field charts in the completed unramified field -/

noncomputable section

set_option autoImplicit false

open IsLocalRing ValuativeRel Topology
open Langlands.LocalGalois Langlands.LocalGalois.Separable Langlands.LocalField
open Langlands.LocalGalois.Separable.UnramifiedCompletion

namespace Langlands.BaseChange.Unitary

variable (F B : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field B] [ValuativeRel B] [TopologicalSpace B]
  [IsNonarchimedeanLocalField B] [Algebra F B]

/-- A completed field embedding with its arithmetic generator and its normalization
on integers of the base field. -/
structure CompletedUnramifiedFieldChart where
  arithmetic : B ≃ₐ[F] B
  embedding : FrobeniusFieldEmbedding F B (Module.finrank F B) arithmetic.toRingEquiv
  order_arithmetic : orderOf arithmetic = Module.finrank F B
  powers_arithmetic (c : B ≃ₐ[F] B) : ∃ j : ℕ, arithmetic ^ j = c
  map_base_integer (x : 𝒪[F]) :
    embedding.fieldMap (algebraMap F B (x : F)) =
      algebraMap (Integers F) (FractionRing (Integers F)) (algebraMap 𝒪[F] (Integers F) x)

private theorem fractionFrobenius_pow_map_integer (m : ℕ) (x : Integers F) :
    (fractionArithmeticFrobenius F ^ m) (algebraMap (Integers F) _ x) =
      algebraMap (Integers F) _ (((arithmeticFrobenius F).toRingEquiv ^ m) x) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [pow_succ', pow_succ', RingAut.mul_apply, RingAut.mul_apply, ih,
      fractionArithmeticFrobenius_algebraMap]
    rfl

namespace CompletedUnramifiedFieldChart

local instance : NontriviallyNormedField F := localNormedField F
local instance : IsUltrametricDist F := localNormedField_ultrametric F
local instance : CompleteSpace F := localNormedField_complete F

/-- The arithmetic fixed field of degree `[B : F]` gives a normalized chart for `B`. -/
theorem nonempty_of_unramified [CharZero F] [FiniteDimensional F B]
    (hi : Continuous (algebraMap F B))
    (hval : ∀ x : F, (LocalFieldData.ofInstances B).discreteValuation (algebraMap F B x) =
      (LocalFieldData.ofInstances F).discreteValuation x) :
    Nonempty (CompletedUnramifiedFieldChart F B) := by
  obtain ⟨E', e', hu'⟩ := exists_arithmeticUnramified_algEquiv F B hi hval
  obtain ⟨hDom, hDVR, hComplete, -, hf⟩ := fixedPoints_arithmeticFrobenius_pow F
  let := hDom
  let := hDVR
  let m := Module.finrank F B
  have hm : 0 < m := Module.finrank_pos
  obtain ⟨E, i, j, τ, hu, hd, hg, -, hj, hgen, hbase, hFrac, hτ, hI, hL, -⟩ := hf m hm
  let : FiniteDimensional F E := Module.finite_of_finrank_pos (hd ▸ hm)
  let : FiniteDimensional F E' := FiniteDimensional.of_injective
    e'.symm.toLinearMap e'.symm.injective
  have hEE' := finiteUnramified_eq_of_finrank F E E' hu hu'
    (hd.trans e'.toLinearEquiv.finrank_eq)
  subst E'
  let c := e'.symm.autCongr τ
  let : NontriviallyNormedField E := FiniteExtension.normedField F E
  let : NormedAlgebra F E := FiniteExtension.normedAlgebra F E
  let : ValuativeRel E := FiniteExtension.valuativeRel F E
  let : IsNonarchimedeanLocalField E := FiniteExtension.isLocalField F E
  let : ContinuousSMul F B := continuousSMul_of_algebraMap F B hi
  have he : Continuous e' := e'.toLinearMap.continuous_of_finiteDimensional
  have he' : Continuous e'.symm := e'.symm.toLinearMap.continuous_of_finiteDimensional
  let eInt : 𝒪[B] ≃+* extensionIntegers F E :=
    (ringOfIntegersEquiv e'.toRingEquiv he he').trans
      (Langlands.ClassFieldTheory.Local.spectralFiniteExtensionIntegerEquiv F E)
  let jB := j.comp e'.toRingHom
  let iB := i.comp eInt.toRingHom
  have hcomp (x : 𝒪[B]) : jB (x : B) = algebraMap (Integers F) _ (iB x) := hFrac (eInt x)
  have hL' : {x | (fractionArithmeticFrobenius F ^ m) x = x} = Set.range jB :=
    hL.trans (e'.surjective.range_comp j).symm
  let v := (LocalFieldData.ofInstances B).discreteValuation
  let w := frobeniusCompletionValuation F
  let : v.Compatible := discreteValuation_compatible B
  let : ValuativeRel (FractionRing (Integers F)) := frobeniusCompletionValuativeRel F
  let : TopologicalSpace (FractionRing (Integers F)) := frobeniusCompletionTopology F
  let : IsValuativeTopology (FractionRing (Integers F)) := frobeniusCompletion_isValuativeTopology F
  let : w.Compatible := Valuation.Compatible.ofValuation _
  have hInt (b : B) : jB b ∈ Set.range (algebraMap (Integers F) _) ↔ b ∈ 𝒪[B] := by
    constructor
    · rintro ⟨z, hz⟩
      have hfix : (fractionArithmeticFrobenius F ^ m) (jB b) = jB b := by
        have hmem : jB b ∈ Set.range jB := ⟨b, rfl⟩
        rwa [← hL'] at hmem
      have hzfix : ((arithmeticFrobenius F).toRingEquiv ^ m) z = z := by
        apply IsFractionRing.injective (Integers F) (FractionRing (Integers F))
        rw [← fractionFrobenius_pow_map_integer F, hz, hfix]
      obtain ⟨y, hy⟩ : z ∈ Set.range i := hI ▸ hzfix
      let a := eInt.symm y
      have ha : iB a = z := (congrArg i (eInt.apply_symm_apply y)).trans hy
      have hab : (a : B) = b := (hj.comp e'.injective) ((hcomp a).trans (ha ▸ hz))
      exact hab ▸ a.2
    · intro hb
      exact ⟨iB ⟨b, hb⟩, (hcomp ⟨b, hb⟩).symm⟩
  have hv : (w.comap jB).IsEquiv v := Valuation.isEquiv_of_val_le_one fun b => by
    change w (jB b) ≤ 1 ↔ v b ≤ 1
    rw [frobeniusCompletionValuation_le_one, hInt, ← v.vle_one_iff, (valuation B).vle_one_iff]
    rfl
  let chart : FrobeniusFieldEmbedding F B m c.toRingEquiv := {
    isDomain := hDom
    isDVR := hDVR
    isComplete := hComplete
    fieldMap := jB
    integerMap := iB
    map_integer := hcomp
    isEmbedding := isEmbedding_of_discreteValuation_comap v w
      (LocalFieldData.ofInstances B).discreteValuation_surjective
      (frobeniusCompletionValuation_surjective F) jB hv
    fixedField := hL'
    mem_integers_iff := hInt
    map_frobenius := fun b => (hτ (e' b)).trans (congrArg j (by simp [c])) }
  refine ⟨⟨c, chart, ?_, ?_, ?_⟩⟩
  · change orderOf (e'.symm.autCongr.toMonoidHom τ) = m
    rw [orderOf_injective e'.symm.autCongr.toMonoidHom e'.symm.autCongr.injective,
      orderOf_eq_card_of_forall_mem_powers hgen, IsGalois.card_aut_eq_finrank F E, hd]
  · intro s
    obtain ⟨k, hk⟩ := hgen (e'.autCongr s)
    refine ⟨k, ?_⟩
    change (e'.symm.autCongr τ) ^ k = s
    rw [← map_pow, hk]
    exact e'.autCongr.symm_apply_apply s
  · intro x
    let eF := RingEquiv.subringCongr (localNormedField_integer F)
    let xE := algebraMap (baseIntegers F) (extensionIntegers F E) (eF.symm x)
    change j (e' (algebraMap F B (x : F))) = _
    rw [e'.commutes]
    change j (xE : E) = _
    rw [hFrac, hbase, eF.apply_symm_apply]

variable {F B}

omit [IsNonarchimedeanLocalField B] in
/-- Every field chart induces the same embedding of the base field. -/
theorem base_map_eq {C : Type*} [Field C] [ValuativeRel C] [TopologicalSpace C]
    [Algebra F C]
    (P : CompletedUnramifiedFieldChart F B) (Q : CompletedUnramifiedFieldChart F C) :
    P.embedding.fieldMap.comp (algebraMap F B) =
      Q.embedding.fieldMap.comp (algebraMap F C) := by
  let := P.embedding.isDomain
  let : IsFractionRing 𝒪[F] F := (Valuation.integer.integers (valuation F)).isFractionRing
  apply IsFractionRing.ringHom_ext (A := 𝒪[F])
  intro x
  change P.embedding.fieldMap (algebraMap F B (x : F)) =
    Q.embedding.fieldMap (algebraMap F C (x : F))
  rw [P.map_base_integer, Q.map_base_integer]

omit [IsNonarchimedeanLocalField B] in
theorem map_frobenius_pow (P : CompletedUnramifiedFieldChart F B) (j : ℕ) (b : B) :
    (fractionArithmeticFrobenius F ^ j) (P.embedding.fieldMap b) =
      P.embedding.fieldMap ((P.arithmetic ^ j) b) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [pow_succ', pow_succ', RingAut.mul_apply, AlgEquiv.mul_apply, ih]
    exact P.embedding.map_frobenius _

theorem nonempty_base [CharZero F] : Nonempty (CompletedUnramifiedFieldChart F F) := by
  apply nonempty_of_unramified F F
  · change Continuous (id : F → F)
    exact continuous_id
  · intro x
    rw [Algebra.algebraMap_self]
    rfl

end CompletedUnramifiedFieldChart

end Langlands.BaseChange.Unitary
