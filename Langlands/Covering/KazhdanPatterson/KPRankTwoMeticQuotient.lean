import Langlands.Covering.KazhdanPatterson.KPGlobalLiftStatement
import Langlands.Representation.Classification.GenericEllipticCharacter
import Langlands.Representation.Classification.SegmentConstituentCentralCharacterProof
import Langlands.Representation.Classification.SegmentHeadProductFiniteness
import Langlands.Representation.CuspidalSupport.AssociationProof
import Langlands.Representation.CuspidalSupport.CuspidalTensorProof
import Langlands.Representation.Filtration.RepresentationLength
import Langlands.LocalField.PadicRealization
import Langlands.JacquetLanglands.PadicSquareIntegrabilityComparison

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson
open Classification GeneralLinear JacquetLanglands HarmonicAnalysis

private theorem size_one_of_proper (B : BlockShape 2) (h : B.length ≠ 1) (i : Fin B.length) :
    B.size i = 1 := by
  have hl := B.length_le
  have hi := i.isLt
  by_contra hn
  have hlt : ∑ _ : Fin B.length, 1 < ∑ j, B.size j :=
    Finset.sum_lt_sum (fun j _ => B.positive j) ⟨i, Finset.mem_univ _, by have := B.positive i; omega⟩
  rw [B.sum_eq] at hlt
  simp at hlt
  omega

private theorem supercuspidal_of_size_one {F : Type} [Field F] [TopologicalSpace F]
    {m : ℕ} (hm : m = 1) {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GeneralLinear m F) V) (ha : IsAdmissible π) : IsSupercuspidal π := by
  refine ⟨ha, fun B hB => False.elim (hB (B.singleBlock_parabolic_eq_top ?_ F))⟩
  have := B.length_le
  have i := (B.indexEquiv.symm ⟨0, by omega⟩).1.isLt
  omega

section Padic
variable {p : ℕ} [Fact p.Prime] {F : PadicField.{0} p} (T : F.TopologicalData)

private theorem proper_product_irreducible (B C : BlockShape 2) (hB : B.length ≠ 1)
    (hC : C.length ≠ 1)
    (A : letI := T.topology; ∀ i, SmoothRep.{0,0,0} ℂ (GeneralLinear (B.size i) F.Carrier))
    (D : letI := T.topology; ∀ i, SmoothRep.{0,0,0} ℂ (GeneralLinear (C.size i) F.Carrier)) :
    letI := T.topology
    (∀ i, (A i).IsIrreducible) → (∀ i, (D i).IsIrreducible) →
    let X := T.normalizedProductInduced B (fun i => (A i).representation)
    let Y := T.normalizedProductInduced C (fun i => (D i).representation)
    Y.IsIrreducible → (∃ f : X.IntertwiningMap Y, f ≠ 0) → X.IsIrreducible := by
  let := T.topology
  intro ha hd X Y hY hf
  let a (i : Fin B.length) : SupercuspidalRep (F := F.Carrier) (n := B.size i) :=
    ⟨A i, ha i, supercuspidal_of_size_one (size_one_of_proper B hB i) _
      (CuspidalSupport.cuspidalEmbedding F T _ (A i) (ha i)).1⟩
  let d (i : Fin C.length) : SupercuspidalRep (F := F.Carrier) (n := C.size i) :=
    ⟨D i, hd i, supercuspidal_of_size_one (size_one_of_proper C hC i) _
      (CuspidalSupport.cuspidalEmbedding F T _ (D i) (hd i)).1⟩
  have hσ := CuspidalSupport.glCuspidalTensor p F T 2 (by decide) B a
  have hτ := CuspidalSupport.glCuspidalTensor p F T 2 (by decide) C d
  have h := CuspidalSupport.cuspidalInductionAssociation p F T 2 B C
    (FiniteTensor.externalSmoothObject A) (FiniteTensor.externalSmoothObject D)
    hσ.1 hσ.2 hτ.1 hτ.2
  obtain ⟨_, s, t, hs, ht, _⟩ := h.2.1.mp (h.1.mpr hf)
  exact repLength_eq_one_iff.mp ((repLength_eq_of_hasSimpleFactors s hs).trans
    ((repLength_eq_of_hasSimpleFactors t ht).symm.trans (repLength_eq_one_iff.mpr hY)))

open RankinSelberg.SupercuspidalLFactorCharacterization

private theorem esssq_reindex {a b : ℕ} (h : a = b) {V : Type} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (GeneralLinear a F.Carrier) V)
    (hρ : T.IsEssentiallySquareIntegrable ρ) :
    T.IsEssentiallySquareIntegrable (ρ.comp (GeneralLinear.reindex (R := F.Carrier)
      (finCongr h)).symm.toMonoidHom) := by
  subst b
  rw [comp_reindex_finCongr_rfl F]
  exact hρ

private theorem metic_of_esssq (n : ℕ) {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GeneralLinear 2 F.Carrier) V) (hπ : π.IsIrreducible)
    (hs : T.IsEssentiallySquareIntegrable π) (χ : F.Carrierˣ →* ℂˣ)
    (hχ : HasScalarCharacter π GeneralLinear.scalar χ)
    (hζ : ∀ ζ : rootsOfUnity n F.Carrier, χ ζ = 1) :
    let := T.topology
    let := T.valuativeRel
    have := T.localField
    IsKPMeticRepresentation n π := by
  let := T.topology
  let := T.valuativeRel
  have := T.localField
  let B : BlockShape 2 := ⟨1, fun _ => 2, fun _ => by decide, by simp⟩
  have he := (isEssentiallySquareIntegrable_iff_padic T π).mpr hs
  refine ⟨B, fun _ => V, fun _ => inferInstance, fun _ => inferInstance, fun _ => π,
    fun _ => χ, fun _ => ⟨hπ, he, hχ, hζ⟩, ?_⟩
  have e := T.singleBlockNormalizedProductEquiv B rfl (W := fun _ => V) (fun _ => π)
    (fun _ => he.isAdmissible.1) ⟨0, by decide⟩
  rw [comp_reindex_finCongr_rfl F π] at e
  exact ⟨e.symm⟩

set_option maxHeartbeats 1500000 in
private theorem padic_metic_quotient (n : ℕ) (ψ : let := T.topology; UnitaryAdditiveCharacter F.Carrier)
    {U V : Type} [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (τ : Representation ℂ (GeneralLinear 2 F.Carrier) U)
    (π : Representation ℂ (GeneralLinear 2 F.Carrier) V) :
    let := T.topology
    let := T.valuativeRel
    have := T.localField
    IsKPMeticRepresentation n τ → Whittaker.IsGeneric ψ 1 π →
      ∀ f : τ.IntertwiningMap π, f ≠ 0 → IsKPMeticRepresentation n π := by
  let := T.topology
  let := T.valuativeRel
  have := T.localField
  dsimp only
  rintro ⟨B, W, hW, mW, ρ, ω, hρ, ⟨e⟩⟩ hπ f hf
  have hirr := hπ.1
  let X := T.normalizedProductInduced B ρ
  let eX : τ.Equiv X := e
  let q := f.comp eX.symm.toIntertwiningMap
  have hq : Function.Surjective q :=
    ((Representation.IsIrreducible.surjective_or_eq_zero f).resolve_right hf).comp eX.symm.surjective
  obtain ⟨d, hHeads, _, ⟨iso⟩⟩ :=
    (genericSegmentProductExhaustion T ψ 1 (SmoothRep.of π hπ.2.1.1)).mp hπ
  let E : π.Equiv d.induced.representation := SmoothRep.equivOfIso iso
  by_cases hd : d.shape.length = 1
  · let i : Fin d.shape.length := ⟨0, by omega⟩
    let e₁ := T.singleBlockNormalizedProductEquiv d.shape hd
      (fun i => (d.blocks i).representation) (fun i => (d.blocks i).isSmooth) i
    have hi := segmentSpecialEssentialSquareIntegrability F T
      (d.segments i) (d.blocks i) (hHeads i).isSegmentQuotient
    have hsq := (T.isEssentiallySquareIntegrable_iff_of_equiv (E.trans e₁)).mpr
      (esssq_reindex T _ _ hi)
    have hχ := T.hasScalarCharacter_normalizedProductInduced B (fun i => (hρ i).2.2.1)
    refine metic_of_esssq T n π hirr hsq _ (hχ.of_surjective q hq) ?_
    intro ζ
    rw [MonoidHom.finsetProd_apply]
    exact Finset.prod_eq_one fun i _ => (hρ i).2.2.2 ζ
  have hX : X.IsIrreducible := by
    by_cases hB : B.length = 1
    · let i : Fin B.length := ⟨0, by omega⟩
      let e₁ := T.singleBlockNormalizedProductEquiv B hB ρ
        (fun i => (hρ i).2.1.isAdmissible.1) i
      exact repLength_eq_one_iff.mp ((repLength_congr e₁).trans (repLength_eq_one_iff.mpr
        ((isIrreducible_comp_reindex_iff F _ _).mpr (hρ i).1)))
    refine proper_product_irreducible T B d.shape hB hd
      (fun i => SmoothRep.of (ρ i) (hρ i).2.1.isAdmissible.1) d.blocks
      (fun i => (hρ i).1) (fun i => (hHeads i).isIrreducible)
      (repLength_eq_one_iff.mp ((repLength_congr E).symm.trans (repLength_eq_one_iff.mpr hirr)))
      ⟨E.toIntertwiningMap.comp q, ?_⟩
    intro hz
    apply hf
    ext x
    apply E.injective
    have hh : E (f (eX.symm (eX x))) = 0 := DFunLike.congr_fun hz (eX x)
    simpa using hh
  have ht : τ.IsIrreducible := repLength_eq_one_iff.mp
    ((repLength_congr eX).trans (repLength_eq_one_iff.mpr hX))
  let ef := f.ofBijective ((Representation.IsIrreducible.bijective_or_eq_zero f).resolve_right hf)
  exact ⟨B, W, hW, mW, ρ, ω, hρ, ⟨ef.symm.trans e⟩⟩

end Padic

/-- In rank two a generic quotient of a metic representation is metic. -/
def KPRankTwoMeticQuotientStatement : Prop :=
  ∀ (K : Type) [Field K] [ValuativeRel K] [TopologicalSpace K]
    [IsNonarchimedeanLocalField K] [CharZero K] (n : ℕ) (ψ : UnitaryAdditiveCharacter K)
    (U V : Type) [AddCommGroup U] [Module ℂ U] [AddCommGroup V] [Module ℂ V]
    (τ : Representation ℂ (GeneralLinear 2 K) U) (π : Representation ℂ (GeneralLinear 2 K) V),
    IsKPMeticRepresentation n τ → Whittaker.IsGeneric ψ 1 π →
      ∀ f : τ.IntertwiningMap π, f ≠ 0 → IsKPMeticRepresentation n π

theorem kpRankTwoMeticQuotient : KPRankTwoMeticQuotientStatement := by
  intro K _ _ _ _ _ n ψ U V _ _ _ _ τ π
  let L := LocalFieldData.ofInstances K
  let p := ringChar L.ResidueField
  have : Fact p.Prime := ⟨L.residueCharacteristic_prime⟩
  have : CharP L.ResidueField p := ⟨ringChar.spec L.ResidueField⟩
  exact padic_metic_quotient (L.toPadicTopologicalData p) n ψ τ π

end Langlands.KazhdanPatterson
