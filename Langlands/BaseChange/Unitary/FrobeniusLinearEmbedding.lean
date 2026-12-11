import Langlands.BaseChange.Unitary.FrobeniusCompletionEmbedding

/-! # Embeddings of unramified extensions compatible with the base field -/

noncomputable section

set_option autoImplicit false

open IsLocalRing ValuativeRel
open scoped WithZero
open Langlands.LocalGalois Langlands.LocalGalois.Separable Langlands.LocalField
open Langlands.LocalGalois.Separable.UnramifiedCompletion

namespace Langlands.BaseChange.Unitary

section Comparison

variable (F : Type*) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]

private local instance : NontriviallyNormedField F := localNormedField F
private local instance : IsUltrametricDist F := localNormedField_ultrametric F
private local instance : CompleteSpace F := localNormedField_complete F

/-- The completed image of an integral element of the base field. -/
def completedBaseIntegerMap (x : baseIntegers F) : FractionRing (Integers F) :=
  algebraMap (Integers F) _ (algebraMap 𝒪[F] (Integers F)
    (RingEquiv.subringCongr (localNormedField_integer F) x))

/-- Two field homomorphisms out of the base field that agree on its integers agree. -/
theorem ringHom_eq_of_baseIntegers {K : Type*} [Field K] (f g : F →+* K)
    (h : ∀ x : baseIntegers F, f x = g x) (x : F) : f x = g x := by
  rcases (baseIntegers F).mem_or_inv_mem x with hx | hx
  · exact h ⟨x, hx⟩
  · have := h ⟨x⁻¹, hx⟩
    simp only [map_inv₀] at this
    exact inv_injective this

/-- Powers of completed Frobenius extend the powers of integral Frobenius. -/
theorem fractionArithmeticFrobenius_pow_integers (m : ℕ) (x : Integers F) :
    (fractionArithmeticFrobenius F ^ m) (algebraMap (Integers F) _ x) =
      algebraMap (Integers F) _ (((arithmeticFrobenius F).toRingEquiv ^ m) x) := by
  change ((IsFractionRing.ringEquivOfRingEquivHom (Integers F) (FractionRing (Integers F))
    (arithmeticFrobenius F).toRingEquiv) ^ m) (algebraMap (Integers F) _ x) = _
  rw [← map_pow]
  exact IsFractionRing.ringEquivOfRingEquiv_algebraMap _ _

variable [CharZero F]

/-- A finite extension `B` of `F` with the same normalized valuation embeds in the
fraction field of the completed maximal unramified integers as the fixed field of the
`m`-th power of arithmetic Frobenius, where `m` is its degree. Arithmetic Frobenius
restricts to an automorphism `c` of `B` over `F` whose powers are all automorphisms
of `B` over `F`, and on the integers of `F` the embedding is the canonical map. -/
theorem exists_linearFrobeniusFieldEmbedding (B : Type*) [Field B] [ValuativeRel B]
    [TopologicalSpace B] [IsNonarchimedeanLocalField B] [Algebra F B] [FiniteDimensional F B]
    (hi : Continuous (algebraMap F B))
    (hval : ∀ x : F, (LocalFieldData.ofInstances B).discreteValuation (algebraMap F B x) =
      (LocalFieldData.ofInstances F).discreteValuation x)
    (m : ℕ) (hm : 0 < m) (hdeg : Module.finrank F B = m) :
    ∃ (c : B ≃ₐ[F] B) (T : FrobeniusFieldEmbedding F B m c.toRingEquiv),
      (∀ σ : B ≃ₐ[F] B, ∃ r : ℕ, c ^ r = σ) ∧
      ∀ x : baseIntegers F, T.fieldMap (algebraMap F B x) = completedBaseIntegerMap F x := by
  obtain ⟨hDom, hDVR, hComplete, -, hf⟩ := fixedPoints_arithmeticFrobenius_pow F
  let := hDom
  let := hDVR
  obtain ⟨E, i, j, τ, hu, hd, hg, -, hj, hgen, hbase, hFrac, hτ, hI, hL, -⟩ := hf m hm
  let : FiniteDimensional F E := Module.finite_of_finrank_pos (hd ▸ hm)
  obtain ⟨E', e, hu'⟩ := exists_arithmeticUnramified_algEquiv F B hi hval
  let : FiniteDimensional F E' := FiniteDimensional.of_injective
    e.symm.toLinearMap e.symm.injective
  have hEE' := finiteUnramified_eq_of_finrank F E E' hu hu'
    (hd.trans (hdeg.symm.trans e.toLinearEquiv.finrank_eq))
  subst E'
  let c : B ≃ₐ[F] B := e.symm.autCongr τ
  have heτ (b : B) : τ (e b) = e (c b) := by
    change τ (e b) = e (e.symm (τ (e b)))
    rw [AlgEquiv.apply_symm_apply]
  have hgenB (σ : B ≃ₐ[F] B) : ∃ r : ℕ, c ^ r = σ := by
    obtain ⟨r, hr⟩ := hgen (e.autCongr σ)
    refine ⟨r, ?_⟩
    change e.symm.autCongr τ ^ r = σ
    rw [← map_pow, hr, ← AlgEquiv.autCongr_symm, MulEquiv.symm_apply_apply]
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
        rw [← fractionArithmeticFrobenius_pow_integers F m, hz, hfix]
      have hmem : z ∈ Set.range iB := hI' ▸ hzfix
      obtain ⟨x, hx⟩ := hmem
      have hb : (x : B) = b := (hj.comp e.injective) ((hcomp x).trans (hx ▸ hz))
      exact hb ▸ x.2
    · intro hb
      exact ⟨iB ⟨b, hb⟩, (hcomp ⟨b, hb⟩).symm⟩
  have hvalEmb : (w.comap jB).IsEquiv v := Valuation.isEquiv_of_val_le_one fun b => by
    change w (jB b) ≤ 1 ↔ v b ≤ 1
    rw [frobeniusCompletionValuation_le_one, hInt, ← v.vle_one_iff,
      (valuation B).vle_one_iff]
    rfl
  refine ⟨c, {
    isDomain := hDom
    isDVR := hDVR
    isComplete := hComplete
    fieldMap := jB
    integerMap := iB
    map_integer := hcomp
    isEmbedding := isEmbedding_of_discreteValuation_comap v w
      (LocalFieldData.ofInstances B).discreteValuation_surjective
      (frobeniusCompletionValuation_surjective F) jB hvalEmb
    fixedField := hL'
    mem_integers_iff := hInt
    map_frobenius := fun b => (hτ (e b)).trans (congrArg j (heτ b)) }, hgenB, fun x => ?_⟩
  change j (e (algebraMap F B x)) = _
  rw [e.commutes]
  have h₁ := hFrac (algebraMap (baseIntegers F) (extensionIntegers F E) x)
  rw [hbase] at h₁
  exact h₁

end Comparison

end Langlands.BaseChange.Unitary
