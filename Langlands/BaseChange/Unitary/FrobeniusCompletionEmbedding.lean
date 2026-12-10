import Langlands.BaseChange.Unitary.FrobeniusQuadraticComparison

/-! Topological field and integer embeddings into the completed unramified field. -/

noncomputable section

set_option autoImplicit false

open IsLocalRing ValuativeRel
open scoped WithZero
open Langlands.LocalGalois Langlands.LocalGalois.Separable Langlands.LocalField
open Langlands.LocalGalois.Separable.UnramifiedCompletion

namespace Langlands.BaseChange.Unitary

/-- A specified local field realized as a fixed subfield of completed Frobenius. -/
structure FrobeniusFieldEmbedding (F B : Type*) [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] [Field B] [ValuativeRel B]
    [TopologicalSpace B] (m : ℕ) (c : B ≃+* B) where
  [isDomain : IsDomain (Integers F)]
  [isDVR : IsDiscreteValuationRing (Integers F)]
  [isComplete : IsAdicComplete (maximalIdeal (Integers F)) (Integers F)]
  fieldMap : B →+* FractionRing (Integers F)
  integerMap : 𝒪[B] →+* Integers F
  map_integer (x : 𝒪[B]) : fieldMap (x : B) = algebraMap (Integers F) _ (integerMap x)
  isEmbedding :
    letI := frobeniusCompletionTopology F
    Topology.IsEmbedding fieldMap
  fixedField : {x | (fractionArithmeticFrobenius F ^ m) x = x} = Set.range fieldMap
  mem_integers_iff (x : B) : fieldMap x ∈ Set.range (algebraMap (Integers F) _) ↔ x ∈ 𝒪[B]
  map_frobenius (x : B) : fractionArithmeticFrobenius F (fieldMap x) = fieldMap (c x)

private theorem fractionArithmeticFrobenius_pow_algebraMap
    (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (m : ℕ) (x : Integers F) :
    (fractionArithmeticFrobenius F ^ m) (algebraMap (Integers F) _ x) =
      algebraMap (Integers F) _ (((arithmeticFrobenius F).toRingEquiv ^ m) x) := by
  change ((IsFractionRing.ringEquivOfRingEquivHom (Integers F) (FractionRing (Integers F))
    (arithmeticFrobenius F).toRingEquiv) ^ m) (algebraMap (Integers F) _ x) = _
  rw [← map_pow]
  exact IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _

section Comparison

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]

local instance : NontriviallyNormedField F := localNormedField F
local instance : IsUltrametricDist F := localNormedField_ultrametric F
local instance : CompleteSpace F := localNormedField_complete F

private theorem nonempty_frobeniusFieldEmbedding (B : Type*) [Field B] [ValuativeRel B]
    [TopologicalSpace B] [IsNonarchimedeanLocalField B] [Algebra F B] [FiniteDimensional F B]
    (hi : Continuous (algebraMap F B)) (m : ℕ) (hm : 0 < m) (c : B ≃+* B)
    (compare : ∀ (E : IntermediateField F (SeparableClosure F)) (τ : E ≃ₐ[F] E),
      ArithmeticUnramified F E → Module.finrank F E = m → IsGalois F E →
      (∀ σ : E ≃ₐ[F] E, ∃ r : ℕ, τ ^ r = σ) →
      ∃ e : B ≃ₐ[F] E, ∀ b : B, τ (e b) = e (c b)) :
    Nonempty (FrobeniusFieldEmbedding F B m c) := by
  obtain ⟨hDom, hDVR, hComplete, -, hf⟩ := fixedPoints_arithmeticFrobenius_pow F
  let := hDom
  let := hDVR
  obtain ⟨E, i, j, τ, hu, hd, hg, -, hj, hgen, -, hFrac, hτ, hI, hL, -⟩ := hf m hm
  obtain ⟨e, heτ⟩ := compare E τ hu hd hg hgen
  let : FiniteDimensional F E := Module.finite_of_finrank_pos (hd ▸ hm)
  let : NontriviallyNormedField E := FiniteExtension.normedField F E
  let : NormedAlgebra F E := FiniteExtension.normedAlgebra F E
  let : ValuativeRel E := FiniteExtension.valuativeRel F E
  let : IsNonarchimedeanLocalField E := FiniteExtension.isLocalField F E
  let : ContinuousSMul F B := continuousSMul_of_algebraMap F B hi
  have he : Continuous e := e.toLinearMap.continuous_of_finiteDimensional
  have he' : Continuous e.symm := e.symm.toLinearMap.continuous_of_finiteDimensional
  let eInt : 𝒪[B] ≃+* extensionIntegers F E :=
    (ringOfIntegersEquiv e.toRingEquiv he he').trans
      (Langlands.ClassFieldTheory.Local.spectralFiniteExtensionIntegerEquiv F E)
  let jB := j.comp e.toRingHom
  let iB := i.comp eInt.toRingHom
  have hcomp (x : 𝒪[B]) : jB (x : B) = algebraMap (Integers F) _ (iB x) :=
    hFrac (eInt x)
  have hI' : {x | ((arithmeticFrobenius F).toRingEquiv ^ m) x = x} = Set.range iB :=
    hI.trans (eInt.surjective.range_comp i).symm
  have hL' : {x | (fractionArithmeticFrobenius F ^ m) x = x} = Set.range jB :=
    hL.trans (e.surjective.range_comp j).symm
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
        rw [← fractionArithmeticFrobenius_pow_algebraMap F m, hz, hfix]
      have hmem : z ∈ Set.range iB := hI' ▸ hzfix
      obtain ⟨x, hx⟩ := hmem
      have hb : (x : B) = b := (hj.comp e.injective) ((hcomp x).trans (hx ▸ hz))
      exact hb ▸ x.2
    · intro hb
      exact ⟨iB ⟨b, hb⟩, (hcomp ⟨b, hb⟩).symm⟩
  have hval : (w.comap jB).IsEquiv v := Valuation.isEquiv_of_val_le_one fun b => by
    change w (jB b) ≤ 1 ↔ v b ≤ 1
    rw [frobeniusCompletionValuation_le_one, hInt, ← v.vle_one_iff,
      (valuation B).vle_one_iff]
    rfl
  exact ⟨{
    isDomain := hDom
    isDVR := hDVR
    isComplete := hComplete
    fieldMap := jB
    integerMap := iB
    map_integer := hcomp
    isEmbedding := isEmbedding_of_discreteValuation_comap v w
      (LocalFieldData.ofInstances B).discreteValuation_surjective
      (frobeniusCompletionValuation_surjective F) jB hval
    fixedField := hL'
    mem_integers_iff := hInt
    map_frobenius := fun b => (hτ (e b)).trans (congrArg j (heτ b)) }⟩

/-- The base field embeds as the fixed field of arithmetic Frobenius. -/
theorem nonempty_frobeniusFieldEmbedding_one : Nonempty (FrobeniusFieldEmbedding F F 1
    (RingEquiv.refl F)) := by
  apply nonempty_frobeniusFieldEmbedding F F (by simpa using continuous_id) 1 (by decide)
  intro E τ _ hd _ _
  have hE := IntermediateField.finrank_eq_one_iff.mp hd
  subst E
  refine ⟨(IntermediateField.botEquiv F (SeparableClosure F)).symm, fun b => ?_⟩
  simpa only [IntermediateField.botEquiv_symm, RingEquiv.refl_apply] using τ.commutes b

end Comparison

section Quadratic

variable {B : Type*} [Field B] [ValuativeRel B] [TopologicalSpace B]
    [IsNonarchimedeanLocalField B] [CharZero B] (c : B ≃+* B)

/-- For an unramified quadratic datum factor, arithmetic Frobenius restricts to
the given nonidentity automorphism. -/
theorem nonempty_frobeniusFieldEmbedding_two (hc : Continuous c)
    (hdeg : Module.finrank (fixedField c) B = 2)
    (hπ : ∃ π : fixedField c, (LocalFieldData.ofInstances B).discreteValuation (π : B) =
      WithZero.exp (-1)) :
    let T := fixedFieldLocalData c hc hπ
    letI := T.topology
    letI := T.valuativeRel
    letI := T.localField
    Nonempty (FrobeniusFieldEmbedding (fixedField c) B 2 c) := by
  let F := fixedField c
  let T := fixedFieldLocalData c hc hπ
  let : TopologicalSpace F := T.topology
  let : ValuativeRel F := T.valuativeRel
  let : IsNonarchimedeanLocalField F := T.localField
  let : FiniteDimensional F B := Module.finite_of_finrank_eq_succ hdeg
  have hi : Continuous (algebraMap F B) := (fixedFieldLocalData_isEmbedding c hc hπ).continuous
  have hval (x : F) : (LocalFieldData.ofInstances B).discreteValuation (algebraMap F B x) =
      (LocalFieldData.ofInstances F).discreteValuation x := by
    change _ = T.discreteValuation x
    rw [fixedFieldLocalData_discreteValuation c hc hπ]
    rfl
  obtain ⟨E', e', hu'⟩ := exists_arithmeticUnramified_algEquiv F B hi hval
  apply nonempty_frobeniusFieldEmbedding F B hi 2 (by decide)
  intro E τ hu hd hg hgen
  let : FiniteDimensional F E := Module.finite_of_finrank_eq_succ hd
  let : FiniteDimensional F E' := FiniteDimensional.of_injective
    e'.symm.toLinearMap e'.symm.injective
  have hEE' := finiteUnramified_eq_of_finrank F E E' hu hu'
    (hd.trans (hdeg.symm.trans e'.toLinearEquiv.finrank_eq))
  subst E'
  let cAlg : B ≃ₐ[F] B := AlgEquiv.ofRingEquiv (f := c) fun b => b.2
  have hcNe : cAlg ≠ 1 := by
    intro h
    let e : B ≃ₐ[F] F := {
      toFun := fun x => ⟨x, DFunLike.congr_fun h x⟩
      invFun := Subtype.val
      left_inv := fun _ => rfl
      right_inv := fun _ => rfl
      map_mul' := fun _ _ => rfl
      map_add' := fun _ _ => rfl
      commutes' := fun _ => rfl }
    have := e.toLinearEquiv.finrank_eq
    rw [Module.finrank_self, hdeg] at this
    contradiction
  have hcard : Nat.card (E ≃ₐ[F] E) = 2 := (IsGalois.card_aut_eq_finrank F E).trans hd
  have hτNe : τ ≠ 1 := by
    intro h
    obtain ⟨r, hr⟩ := hgen (e'.autCongr cAlg)
    rw [h, one_pow, ← map_one e'.autCongr] at hr
    exact hcNe ((e'.autCongr.injective hr).symm)
  have hτc : τ = e'.autCongr cAlg := by
    obtain ⟨_, _, hsuniq⟩ := (Nat.card_eq_two_iff' (1 : E ≃ₐ[F] E)).mp hcard
    exact (hsuniq τ hτNe).trans (hsuniq (e'.autCongr cAlg)
      (fun h => hcNe (e'.autCongr.injective (h.trans (map_one _).symm)))).symm
  refine ⟨e', fun b => ?_⟩
  rw [hτc]
  change e' (c (e'.symm (e' b))) = e' (c b)
  rw [e'.symm_apply_apply]

end Quadratic

end Langlands.BaseChange.Unitary
