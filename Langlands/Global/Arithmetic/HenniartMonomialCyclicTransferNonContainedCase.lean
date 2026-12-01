import Langlands.Global.Arithmetic.HenniartMonomialMackey
import Langlands.Automorphic.Unramified.RelativeWeilBaseChangeAssociation
import Langlands.Automorphic.Unramified.WeakAutomorphicInductionUnitaryCentralCharacter
import Langlands.Weil.Representation.RestrictionTwistRigidity
import Langlands.Automorphic.Unramified.IsobaricCyclicTransferStatement
import Langlands.Automorphic.AssociatedUniquenessStatement
import Langlands.Automorphic.AssociatedDeterminantTwistProof
import Langlands.Automorphic.WeakInductionAssociationProof
import Langlands.ClassFieldTheory.Global.RelativeWeilTransferNormProof
import Langlands.ClassFieldTheory.Global.RelativeWeilTransferReciprocityProof
import Langlands.ClassFieldTheory.Global.RelativeWeilLocalTower
import Langlands.ClassFieldTheory.Global.RelativeWeilMap
import Langlands.ClassFieldTheory.Global.RelativeWeilLocalCosets
import Langlands.Global.Arithmetic.CyclicNormKernelCharacterProof
import Langlands.Global.HeckeConjugateInverseUnitary
import Langlands.Representation.Classification.Cosocle
import Langlands.Representation.Twist.SubquotientProof

/-!
# Monomial cyclic transfer when the cyclic field is not inside the inducing field
-/

noncomputable section

set_option autoImplicit false

universe uW uP

namespace Langlands.ClassFieldTheory.Global.RelativeWeilGroup

open Langlands.Global

attribute [local instance] relativeGaloisTopology

section Galois

variable (c : FundamentalClass.ClassFamily.{0}) (F E D L : Type)
  [Field F] [NumberField F] [Field E] [NumberField E] [Field D] [NumberField D]
  [Field L] [NumberField L] [Algebra F E] [Algebra F D] [Algebra F L]
  [Algebra E L] [Algebra D L] [IsScalarTower F E L] [IsScalarTower F D L]
  [IsGalois F E] [IsGalois F L] (h : FundamentalClass.Restriction c)

/-- If `E / F` is Galois of prime degree and the image of `E` in `L` is not contained in
the image of `D`, then `W_{L/F} = W_{L/D} W_{L/E}`. -/
theorem exists_mul_eq_of_not_forall_mem_range (hprime : (Module.finrank F E).Prime)
    (hnot : ¬ ∀ e : E, ∃ d : D, algebraMap D L d = algebraMap E L e)
    (g : RelativeWeilGroup c F L) :
    ∃ a ∈ (restrictionInclusion c F L D h).toMonoidHom.range,
      ∃ b ∈ (restrictionInclusion c F L E h).toMonoidHom.range, a * b = g := by
  classical
  let _ : IsGalois E L := IsGalois.tower_top_of_isGalois F E L
  let _ : IsGalois D L := IsGalois.tower_top_of_isGalois F D L
  set H := (restrictionInclusion c F L D h).toMonoidHom.range with hH
  set K := (restrictionInclusion c F L E h).toMonoidHom.range with hK
  have hKeq : K = ((AlgEquiv.restrictNormalHom E : (L ≃ₐ[F] L) →* (E ≃ₐ[F] E)).ker).comap
      (projection c F L) := by
    rw [hK, range_restrictionInclusion, range_restrictScalarsHom_eq_ker F E L]
  have hKn : K.Normal := by
    rw [hKeq]
    infer_instance
  have hKi : K.index = Module.finrank F E := by
    rw [hKeq, Subgroup.index_comap_of_surjective _ (projection_surjective c F L),
      Subgroup.index_ker, MonoidHom.range_eq_top.mpr (AlgEquiv.restrictNormalHom_surjective L),
      Subgroup.card_top, IsGalois.card_aut_eq_finrank]
  have hle : K ≤ H ⊔ K := le_sup_right
  have hdvd : (H ⊔ K).index ∣ Module.finrank F E := hKi ▸ Subgroup.index_dvd_of_le hle
  rcases hprime.eq_one_or_self_of_dvd _ hdvd with h1 | hℓ
  · have htop : H ⊔ K = ⊤ := Subgroup.index_eq_one.mp h1
    have hg : g ∈ ((H ⊔ K : Subgroup _) : Set (RelativeWeilGroup c F L)) := by
      rw [htop]
      exact Subgroup.mem_top g
    rw [Subgroup.mul_normal H K] at hg
    obtain ⟨a, ha, b, hb, hab⟩ := Set.mem_mul.mp hg
    exact ⟨a, ha, b, hb, hab⟩
  · exfalso
    have hrel : K.relIndex (H ⊔ K) = 1 := by
      have hmul := Subgroup.relIndex_mul_index hle
      rw [hℓ, hKi] at hmul
      exact (Nat.mul_eq_right hprime.ne_zero).mp hmul
    have hHK : H ≤ K := le_sup_left.trans (Subgroup.relIndex_eq_one.mp hrel)
    apply hnot
    intro e
    have hfix : ∀ f : L ≃ₐ[D] L, f (algebraMap E L e) = algebraMap E L e := by
      intro f
      obtain ⟨t, ht⟩ := projection_surjective c F L (AlgEquiv.restrictScalars F f)
      have htH : t ∈ H := by
        rw [hH, range_restrictionInclusion]
        exact ⟨f, ht.symm⟩
      have htK := hHK htH
      rw [hK, range_restrictionInclusion] at htK
      obtain ⟨τ, hτ⟩ := htK
      have hτf : AlgEquiv.restrictScalars F τ = AlgEquiv.restrictScalars F f :=
        hτ.trans ht
      have := congrArg (fun σ : L ≃ₐ[F] L => σ (algebraMap E L e)) hτf
      simp only [AlgEquiv.restrictScalars_apply] at this
      rw [← this]
      exact τ.commutes e
    obtain ⟨d, hd⟩ := (IsGalois.mem_range_algebraMap_iff_fixed (F := D) (algebraMap E L e)).mpr
      hfix
    exact ⟨d, hd⟩

end Galois

/-- A direct sum indexed by `Fin 1` of a constant family is its unique summand. -/
def directSumConstFinOneEquiv {G : Type} [Group G]
    (B : FiniteRepresentation.{0, 0, uW} ℂ G) :
    FiniteRepresentation.Equiv (FiniteRepresentation.directSum fun _ : Fin 1 => B) B :=
  Representation.Equiv.mk (DirectSum.lid ℂ B (Fin 1)) fun g => by
    apply LinearMap.ext
    intro x
    rw [LinearMap.comp_apply, LinearMap.comp_apply]
    erw [DirectSum.lid_apply, DirectSum.lid_apply]
    rfl

section Transfer

open Langlands.Automorphic CuspidalOperatorRealization

variable (c : FundamentalClass.ClassFamily.{0}) (F E D L : Type)
  [Field F] [NumberField F] [Field E] [NumberField E] [Field D] [NumberField D]
  [Field L] [NumberField L] [Algebra F E] [Algebra F D] [Algebra F L]
  [Algebra E L] [Algebra D L] [IsScalarTower F E L] [IsScalarTower F D L]
  [IsGalois F E] [IsGalois F L] (h : FundamentalClass.Restriction c)

/-- The monomial cyclic transfer when the image of `E` in `L` is not contained in that of
`D`: the restriction of the induced reciprocity representation is irreducible, the weak
induction `π` is not isomorphic to its twist by the norm-kernel character of `E / F`, and its
cuspidal weak base change from Arthur–Clozel III.4.2(a) is associated with the restriction. -/
theorem monomialCyclicTransfer_of_not_forall_mem_range
    (hLift : Langlands.Automorphic.Unramified.CyclicPrimeIsobaricLiftStatement.{0, 0, uP, uP})
    (hUnique : AssociatedRepresentationUniquenessStatement.{0, uW, uW, uP, uP})
    (hc : IsArithmeticClassFamily c)
    [NumberField.IsCMField F] [NumberField.IsCMField D]
    [CompactSpace (AdeleQuotient F)] [CompactSpace (AdeleQuotient E)]
    (hprime : (Module.finrank F E).Prime)
    (ξ : HeckeCharacter D) {r : ℕ} (π : CuspidalOperatorRealization.IsoClass F r)
    (hreg : Harris.IsRelativelyRegular F ξ) (hconj : Harris.IsConjugateInverse ξ)
    (hπ : π.IsWeakAutomorphicInductionOf.{0, 0, uP} ξ)
    (hnot : ¬ ∀ e : E, ∃ d : D, algebraMap D L d = algebraMap E L e) :
    letI : IsGalois E L := IsGalois.tower_top_of_isGalois F E L
    ∃ (k : ℕ) (πE : Fin k → PositiveRankCuspidalClass E)
      (A : Fin k → FiniteRepresentation.{0, 0, uW} ℂ (RelativeWeilGroup c E L)),
      (∀ i, (A i).IsIrreducible ∧ (A i).IsUnitary ∧
        IsWeaklyAssociatedClass.{0, uW, uP} (A i) (πE i).2) ∧
      Nonempty (FiniteRepresentation.Equiv
        (FiniteRepresentation.restrict (restrictionInclusion c F L E h).toMonoidHom
          (inducedReciprocityRepresentation.{0, uW} c F D L h ξ))
        (FiniteRepresentation.directSum A)) ∧
      IsobaricData.IsUnitary (Finset.univ.val.map πE : IsobaricData E) ∧
      IsobaricData.IsWeakBaseChangeOf.{0, 0, uP, uP} (Finset.univ.val.map πE)
        (IsobaricData.ofCuspidal (PositiveRankCuspidalClass.ofFixedRank π)) := by
  classical
  let _ : IsGalois E L := IsGalois.tower_top_of_isGalois F E L
  let _ : IsGalois D L := IsGalois.tower_top_of_isGalois F D L
  have hξ : ξ.IsUnitary := HeckeConjugateInverse.isUnitary_of_isConjugateInverse ξ hconj
  let ι := (restrictionInclusion c F L E h).toMonoidHom
  let H := (restrictionInclusion c F L D h).toMonoidHom.range
  let I := inducedReciprocityRepresentation.{0, uW} c F D L h ξ
  obtain ⟨k, x, hx, hA, ⟨eA⟩⟩ :=
    exists_mackey_reciprocity_decomposition.{uW} c F E D L h ξ hreg hξ
  -- a single double coset `W_{L/D} \ W_{L/F} / W_{L/E}`
  have hk : k = 1 := by
    have hone : ∀ q : DoubleCoset.Quotient (H : Set (RelativeWeilGroup c F L)) ι.range,
        q = DoubleCoset.mk H ι.range 1 := by
      intro q
      rw [← DoubleCoset.out_eq' q, DoubleCoset.eq]
      obtain ⟨a, ha, b, hb, hab⟩ :=
        exists_mul_eq_of_not_forall_mem_range c F E D L h hprime hnot q.out
      exact ⟨a⁻¹, H.inv_mem ha, b⁻¹, ι.range.inv_mem hb, by rw [← hab]; group⟩
    have hcard := Nat.card_eq_of_bijective _ hx
    rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hcard
    rw [hcard, Nat.card_eq_one_iff_unique]
    exact ⟨⟨fun q q' => (hone q).trans (hone q').symm⟩, ⟨DoubleCoset.mk H ι.range 1⟩⟩
  subst hk
  set A := fun i => mackeyReciprocityConstituent.{uW} c F E D L h ξ (x i) with hAdef
  have hAconst : A = fun _ : Fin 1 => A 0 := funext fun i => by rw [Fin.fin_one_eq_zero i]
  let e₀ : FiniteRepresentation.Equiv (FiniteRepresentation.restrict ι I) (A 0) :=
    eA.trans (hAconst ▸ directSumConstFinOneEquiv (A 0))
  -- the norm-kernel character and the corresponding character of `W_{L/F}`
  let _ : Fact (Module.finrank F E).Prime := ⟨hprime⟩
  let _ : IsCyclic (E ≃ₐ[F] E) := isCyclic_of_prime_card (IsGalois.card_aut_eq_finrank F E)
  obtain ⟨η, hη⟩ := (HeckeCharacter.cyclicNormKernelCharacter.{0, 0} F E).1
  have hηord := ((HeckeCharacter.cyclicNormKernelCharacter.{0, 0} F E).2 η hη).1
  let χ := reciprocityCharacter c F L η
  have hχι : ∀ t, χ (ι t) = 1 := by
    intro t
    change (η (transfer c F L (restrictionInclusion c F L E h t)))⁻¹ = 1
    rw [transferNormCompatibility c F E L h t, (hη _).mpr ⟨_, rfl⟩, inv_one]
  have hχ1 : χ ≠ 1 := by
    intro h1
    obtain ⟨I', hI', hc'⟩ := hc
    have hsurj := (relativeWeilTransferReciprocity I' hI' c hc' F L).1
    apply hprime.one_lt.ne'
    rw [← hηord, orderOf_eq_one_iff]
    ext y
    obtain ⟨g, rfl⟩ := hsurj y
    have hg := congrArg (fun φ : RelativeWeilGroup c F L →* ℂˣ => φ g) h1
    change (η (transfer c F L g))⁻¹ = 1 at hg
    rw [inv_eq_one] at hg
    rw [hg]
    rfl
  -- association of the induced representation with `π`
  have hIπ : IsWeaklyAssociatedClass.{0, uW, uP} I π :=
    weakInductionAssociation.{0, uW, uP} c hc h F D L π ξ hπ
  have hIrr : I.IsIrreducible := inducedReciprocityRepresentation_isIrreducible c F D L h ξ hreg
  have hres : (FiniteRepresentation.restrict ι I).IsIrreducible :=
    (CentralEigenspaceSplitting.isIrreducible_iff_of_equiv e₀).mpr (hA 0).1
  -- `π` is not isomorphic to its twist by `η`
  have hnotwist : ¬ IsoClass.IsFiniteOrderDeterminantTwist η π π := by
    intro htw
    have h2 := classTwistAssociation.{0, uW, uP, uP} c hc F L I π π η htw hIπ
    have hss : I.IsSemisimple := Classification.isSemisimpleRepresentation_of_isIrreducible hIrr
    have hss' : (FiniteRepresentation.twist χ I).IsSemisimple :=
      Classification.isSemisimpleRepresentation_of_isIrreducible
        ((isIrreducible_twist_iff χ I.representation).mpr hIrr)
    obtain ⟨e⟩ := hUnique c hc F L π I (FiniteRepresentation.twist χ I) hss hss' hIπ h2
    exact hχ1 (FiniteRepresentation.eq_one_of_equiv_twist_of_isIrreducible_restrict ι I hres χ
      hχι e)
  -- Arthur–Clozel III.4.2(a)
  obtain ⟨S, rfl⟩ := π.exists_representative
  have hSu : HasUnitaryCentralCharacter S :=
    Unramified.hasUnitaryCentralCharacter_of_isWeakAutomorphicInductionOf S ξ hξ hπ
  obtain ⟨d, hdU, hd⟩ := hLift F E hprime η hη r S hSu hnotwist
  have hbc := (hd _ hdU).mpr rfl
  have hmap : (Finset.univ.val.map fun _ : Fin 1 => PositiveRankCuspidalClass.ofFixedRank d) =
      IsobaricData.ofCuspidal (PositiveRankCuspidalClass.ofFixedRank d) := rfl
  refine ⟨1, fun _ => PositiveRankCuspidalClass.ofFixedRank d, A, ?_, ⟨eA⟩, ?_, ?_⟩
  · intro i
    rw [Fin.fin_one_eq_zero i]
    refine ⟨(hA 0).1, (hA 0).2, ?_⟩
    have hIiso : IsWeaklyAssociatedIsobaric.{0, uW, uP} I
        (IsobaricData.ofCuspidal (PositiveRankCuspidalClass.ofFixedRank S.isoClass)) :=
      (isWeaklyAssociatedIsobaric_ofCuspidal_iff I S.isoClass).mpr hIπ
    have hr := IsWeaklyAssociatedIsobaric.restrict_of_weakBaseChange
      localRelativeWeilMapTower h hIiso hbc
    exact (isWeaklyAssociatedIsobaric_ofCuspidal_iff _ d).mp (hr.of_equiv e₀)
  · rw [hmap]
    exact hdU
  · rw [hmap]
    exact hbc

end Transfer

end Langlands.ClassFieldTheory.Global.RelativeWeilGroup
