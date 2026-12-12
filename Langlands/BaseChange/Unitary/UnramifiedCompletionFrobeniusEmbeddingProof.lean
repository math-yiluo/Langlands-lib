import Langlands.BaseChange.Unitary.UnramifiedCompletionFrobeniusEmbeddingStatement
import Langlands.ClassFieldTheory.Global.Artin.ArtinUniqueness
import Langlands.Global.AdelicFunctoriality.CompletedRamification
import Langlands.Global.AdelicFunctoriality.LocalDegree
import Nyll.ClassFieldTheory.AlgebraicNumberTheory.Completion.IntegerRingComparison

/-! # Arithmetic Frobenius in a finite unramified completion -/

noncomputable section

open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsLocalRing
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.LocalField
open Langlands.LocalGalois.Separable.UnramifiedCompletion
open scoped FiniteExtension NumberField ValuativeRel WithZero

universe u v

namespace Langlands.BaseChange.Unitary

attribute [local instance] FiniteCompletion.valuativeRel FiniteCompletion.isNonarchimedeanLocalField

private local instance (K : Type u) [Field K] [NumberField K] (p : FinitePlace K) :
    CharZero (FiniteCompletion K p) :=
  charZero_of_injective_algebraMap (algebraMap K (FiniteCompletion K p)).injective

variable {K : Type u} {L : Type v} [Field K] [NumberField K] [Field L] [NumberField L]
  [Algebra K L]

private theorem discreteValuation_finiteCompletion (p : FinitePlace K) :
    (LocalFieldData.ofInstances (FiniteCompletion K p)).discreteValuation =
      (Valued.v : Valuation (FiniteCompletion K p) ℤᵐ⁰) := by
  let D := LocalFieldData.ofInstances (FiniteCompletion K p)
  let := discreteValuation_compatible (FiniteCompletion K p)
  apply Langlands.LocalField.valuation_eq_of_isEquiv_of_surjective _ D.discreteValuation_surjective
    (p.valuedAdicCompletion_surjective K)
  intro x y
  exact (Valuation.Compatible.vle_iff_le (v := D.discreteValuation) x y).symm.trans
    (FiniteCompletion.valuativeRel_vle p x y)

private theorem discreteValuation_completionMap (p : FinitePlace K) (q : FinitePlace L)
    [q.asIdeal.LiesOver p.asIdeal] [Algebra.IsUnramifiedAt (𝓞 K) q.asIdeal]
    (x : FiniteCompletion K p) :
    (LocalFieldData.ofInstances (FiniteCompletion L q)).discreteValuation
        (algebraMap (FiniteCompletion K p) (FiniteCompletion L q) x) =
      (LocalFieldData.ofInstances (FiniteCompletion K p)).discreteValuation x := by
  rw [discreteValuation_finiteCompletion, discreteValuation_finiteCompletion]
  exact (FiniteExtension.valuation_completionMap p q x).trans
    (by rw [Ideal.ramificationIdx_eq_one q.asIdeal (𝓞 K), pow_one])

private theorem exists_embedding (p : FinitePlace K) (q : FinitePlace L)
    [FiniteDimensional K L] [IsGalois K L] [q.asIdeal.LiesOver p.asIdeal]
    [Algebra.IsUnramifiedAt (𝓞 K) q.asIdeal] :
    let F := FiniteCompletion K p
    let B := FiniteCompletion L q
    ∃ (c : B ≃ₐ[F] B)
      (T : FrobeniusFieldEmbedding F B (Module.finrank F B) c.toRingEquiv),
      orderOf c = Module.finrank F B ∧
      ∀ a : F, T.fieldMap (algebraMap F B a) = completedBaseFieldMap F a := by
  let F := FiniteCompletion K p
  let B := FiniteCompletion L q
  let := isGalois_adicCompletion p q
  obtain ⟨c, T, hgen, hbase⟩ :=
    exists_linearFrobeniusFieldEmbedding F B (FiniteExtension.continuous_completionMap p q)
      (discreteValuation_completionMap p q) (Module.finrank F B) Module.finrank_pos rfl
  refine ⟨c, T, ?_, T.fieldMap_algebraMap F hbase⟩
  rw [← IsGalois.card_aut_eq_finrank F B]
  exact orderOf_eq_card_of_forall_mem_powers hgen

private def completionIntegerEquiv (p : FinitePlace K) :
    p.adicCompletionIntegers K ≃+* 𝒪[FiniteCompletion K p] :=
  RingEquiv.subringCongr (by
    ext x
    change (Valued.v x : ℤᵐ⁰) ≤ 1 ↔ ValuativeRel.valuation (FiniteCompletion K p) x ≤ 1
    rw [← (ValuativeRel.valuation (FiniteCompletion K p)).vle_one_iff]
    simpa only [map_one] using (FiniteCompletion.valuativeRel_vle p x 1).symm)

private def globalIntegerMap (p : FinitePlace K) : (𝓞 K) →+* 𝒪[FiniteCompletion K p] :=
  (completionIntegerEquiv p).toRingHom.comp
    ((finitePlaceCompletionIntegerRingEquiv p).toRingHom.comp (finitePlaceIntegerToCompletion p))

private theorem globalIntegerMap_coe (p : FinitePlace K) (x : 𝓞 K) :
    (globalIntegerMap p x : FiniteCompletion K p) =
      algebraMap K (FiniteCompletion K p) (x : K) := by
  change finitePlaceCompletionRingEquiv p
    (algebraMap K (ChosenFinitePlaceBaseCompletion (K := K) p) (x : K)) = _
  exact finitePlaceCompletionRingEquiv_toCompletion p x

private def completionResidueEquiv (p : FinitePlace K) :
    (𝓞 K ⧸ p.asIdeal) ≃+* 𝓀[FiniteCompletion K p] :=
  (finitePlaceIdealResidueEquivCompletion p).trans
    (ResidueField.mapEquiv ((finitePlaceCompletionIntegerRingEquiv p).trans
      (completionIntegerEquiv p)))

private theorem completionResidueEquiv_mk (p : FinitePlace K) (x : 𝓞 K) :
    completionResidueEquiv p (Ideal.Quotient.mk p.asIdeal x) =
      residue (𝒪[FiniteCompletion K p]) (globalIntegerMap p x) := by
  simp only [completionResidueEquiv, RingEquiv.trans_apply,
    finitePlaceIdealResidueEquivCompletion_apply_mk, ResidueField.mapEquiv_apply,
    ResidueField.map_residue]
  rfl

section Residue

variable {F B : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field B] [ValuativeRel B] [TopologicalSpace B]
  {m : ℕ} {c : B ≃+* B} (T : FrobeniusFieldEmbedding F B m c)

private theorem integerMap_isLocalHom : IsLocalHom T.integerMap := by
  let := T.isDomain
  refine ⟨fun x hx => ?_⟩
  obtain ⟨u, hu⟩ := hx
  have hx0 : (x : B) ≠ 0 := by
    intro h
    have h' := T.map_integer x
    rw [h, map_zero, ← hu] at h'
    exact (u.isUnit.map (algebraMap (Integers F) (FractionRing (Integers F)))).ne_zero h'.symm
  have hinv : (x : B)⁻¹ ∈ 𝒪[B] := by
    refine (T.mem_integers_iff _).1 ⟨↑u⁻¹, ?_⟩
    rw [map_inv₀, T.map_integer, ← hu]
    exact Units.val_inv_eq_inv_val (Units.map
      (algebraMap (Integers F) (FractionRing (Integers F))).toMonoidHom u)
  refine ⟨⟨x, ⟨(x : B)⁻¹, hinv⟩, ?_, ?_⟩, rfl⟩
  · exact Subtype.ext (mul_inv_cancel₀ hx0)
  · exact Subtype.ext (inv_mul_cancel₀ hx0)

include T in
private theorem residue_eq_pow_of_frobenius {x y : 𝒪[B]} (h : c (x : B) = (y : B)) :
    residue (𝒪[B]) y = residue (𝒪[B]) x ^ Nat.card 𝓀[F] := by
  let := T.isDomain
  let := integerMap_isLocalHom T
  have hxy : arithmeticFrobenius F (T.integerMap x) = T.integerMap y := by
    apply IsFractionRing.injective (Integers F) (FractionRing (Integers F))
    rw [← fractionArithmeticFrobenius_algebraMap, ← T.map_integer, T.map_frobenius, h,
      T.map_integer]
  apply (ResidueField.map T.integerMap).injective
  rw [map_pow, ResidueField.map_residue, ResidueField.map_residue, ← hxy,
    residue_arithmeticFrobenius]

end Residue

private theorem restrictNormal_isArithFrobAt (p : FinitePlace K) (q : FinitePlace L)
    [FiniteDimensional K L] [IsGalois K L] [q.asIdeal.LiesOver p.asIdeal]
    {c : FiniteCompletion L q ≃ₐ[FiniteCompletion K p] FiniteCompletion L q}
    (T : FrobeniusFieldEmbedding (FiniteCompletion K p) (FiniteCompletion L q)
      (Module.finrank (FiniteCompletion K p) (FiniteCompletion L q)) c.toRingEquiv) :
    (NumberField.RingOfIntegers.mapAlgHom
      ((c.toAlgHom.restrictScalars K).restrictNormal' L)).IsArithFrobAt q.asIdeal := by
  let σ := (c.toAlgHom.restrictScalars K).restrictNormal' L
  have hcard : Nat.card 𝓀[FiniteCompletion K p] = Nat.card (𝓞 K ⧸ p.asIdeal) :=
    Nat.card_congr (completionResidueEquiv p).symm.toEquiv
  intro x
  change NumberField.RingOfIntegers.mapAlgHom σ x -
    x ^ Nat.card (𝓞 K ⧸ q.asIdeal.under (𝓞 K)) ∈ q.asIdeal
  rw [← Ideal.Quotient.eq, map_pow, ← Ideal.LiesOver.over (P := q.asIdeal) (p := p.asIdeal)]
  apply (completionResidueEquiv q).injective
  rw [map_pow, completionResidueEquiv_mk, completionResidueEquiv_mk, ← hcard]
  apply residue_eq_pow_of_frobenius T
  rw [globalIntegerMap_coe, globalIntegerMap_coe]
  exact (AlgHom.restrictNormal_commutes (c.toAlgHom.restrictScalars K) L (x : L)).symm

/-- The arithmetic Frobenius of the completed unramified field extends the
arithmetic Frobenius at the underlying global prime. -/
theorem unramifiedCompletionFrobeniusEmbedding :
    UnramifiedCompletionFrobeniusEmbeddingStatement := by
  intro K L _ _ _ _ _ _ _ p q hq
  let := q.property
  let := hq
  obtain ⟨c, T, ho, hb⟩ := exists_embedding p q.val
  refine ⟨c, T, ho, hb, fun x => ?_⟩
  have hσ := Langlands.ClassFieldTheory.Global.Artin.eq_of_isArithFrobAt_mapAlgHom q.val hq
    (restrictNormal_isArithFrobAt p q.val T)
    (IsArithFrobAt.arithFrobAt (𝓞 K) (L ≃ₐ[K] L) q.val.asIdeal)
  exact (AlgHom.restrictNormal_commutes (c.toAlgHom.restrictScalars K) L x).symm.trans
    (congrArg (fun σ : L ≃ₐ[K] L => algebraMap L (FiniteCompletion L q.val) (σ x)) hσ)

end Langlands.BaseChange.Unitary
