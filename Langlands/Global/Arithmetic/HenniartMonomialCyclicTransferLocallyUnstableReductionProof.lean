import Langlands.Global.Arithmetic.HenniartMonomialCyclicTransferLocallyUnstableReductionStatement
import Langlands.Global.Arithmetic.HenniartMonomialCyclicTransferContainedCase
import Langlands.Global.Arithmetic.HenniartMonomialCyclicTransferNonContainedCase
import Langlands.Global.Arithmetic.HarrisConjugateSelfDualSupercuspidalConjPlaceProof
import Langlands.Global.Arithmetic.HarrisSplitPlaceNeConjPlaceProof
import Langlands.Automorphic.Unramified.ContragredientWeakInduction
import Langlands.Automorphic.Unramified.CuspidalSpectralRigidityProof
import Langlands.Automorphic.LocalDeterminantTwist

/-! # Monomial cyclic transfer from the restricted cyclic lift and local twist condition -/

noncomputable section

set_option autoImplicit false

universe uK uW uP

namespace Langlands.Global

open Langlands.Automorphic Langlands.Automorphic.CuspidalOperatorRealization
open Langlands.ClassFieldTheory.Global Langlands.ClassFieldTheory.Global.RelativeWeilGroup
open LocalFactor.CommonClosure

attribute [local instance] relativeGaloisTopology

/-- The one-place Proposition 4.8 and spectral rigidity give supercuspidality at
the two distinct conjugate auxiliary places. -/
private theorem auxiliaryPlace_supercuspidal_of_isWeakAutomorphicInductionOf
    (hProp : Harris.Proposition48AuxiliaryExactStabilizerSpacedStatement.{uK, uP})
    (F D Lg : Type) [Field F] [NumberField F] [Field D] [NumberField D]
    [Field Lg] [NumberField Lg] [NumberField.IsCMField F] [NumberField.IsCMField D]
    [Algebra F D] [Algebra F Lg] [Algebra D Lg] [IsScalarTower F D Lg]
    [CompactSpace (AdeleQuotient F)]
    (ξ : HeckeCharacter D) {r : ℕ} (π : IsoClass F r)
    (hπ : π.IsWeakAutomorphicInductionOf.{0, 0, uP} ξ)
    {p : ℕ} [Fact p.Prime] (K : PadicField.{uK} p) (K' : Extension K)
    (e : ReciprocityFamily K) (χ χs : FieldCharacter K K')
    (K₀ : IntermediateField ℚ F) (P Ps : Harris.PlaceDatum K K' F D Lg)
    (he : NormalizedReciprocity K e)
    (hD : Harris.IsProposition48ExactStabilizerSpacedDatum e χ χs K₀ P Ps ξ) :
    Ps.v ≠ Harris.conjPlace F Ps.v ∧
      π.HasSupercuspidalComponent.{0, uP} Ps.v ∧
      π.HasSupercuspidalComponent.{0, uP} (Harris.conjPlace F Ps.v) := by
  obtain ⟨⟨h₁, h₂, h₃, -, -, -, -, h₈, h₉, h₁₀, h₁₁, -, -, h₁₄, h₁₅, h₁₆, h₁₇, -, h₁₉⟩,
    hEven, hSpaced⟩ := hD
  let Q : Harris.Proposition48Problem.{uK} :=
    { p := p
      F := K
      F' := K'
      E := F
      E' := D
      L := Lg
      e := e
      χ := χ
      χs := χs
      K₀ := K₀
      P := P
      Ps := Ps
      ξ := ξ }
  have hQ : Q.IsAuxiliaryExactStabilizerValid :=
    ⟨he, h₁, h₂, h₃, h₈, h₉, h₁₀, h₁₁, h₁₄, h₁₅, h₁₆, h₁₇, h₁₉⟩
  have hSpacing : Q.IsSpaced := ⟨hEven, hSpaced⟩
  obtain ⟨r', c, hc, -, hcsd, hsc⟩ := hProp Q hQ hSpacing
  obtain ⟨s, hs, hsξ⟩ := hπ
  obtain ⟨t, ht, htξ⟩ := hc
  have hr₁ : r + 1 = Module.finrank F D := hsξ.1
  have hr₂ : r' + 1 = Module.finrank F D := htξ.1
  obtain rfl : r' = r := by omega
  have hπc : π = c :=
    IsoClass.eq_of_sameEulerPolynomials
      (Automorphic.Unramified.cuspidalSpectralRigidity.{0, uP}.2.2 F) hs ht
      (hsξ.sameEulerPolynomials htξ)
  subst hπc
  exact ⟨Harris.splitPlaceNeConjPlace p F K₀ Ps.v h₁ h₈, hsc,
    Harris.conjugateSelfDualSupercuspidalConjPlace F r' π Ps.v hcsd hsc⟩

/-- A global determinant self-twist fixes each irreducible local component. -/
private theorem not_isFiniteOrderDeterminantTwist_of_not_hasTwistStable
    {F : Type} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)] {r : ℕ}
    (η : HeckeCharacter F) (S : CuspidalOperatorRealization F r) (v : FinitePlace F)
    (hsc : S.isoClass.HasSupercuspidalComponent.{0, uP} v)
    (hLocal : ¬ S.HasTwistStableSupercuspidalComponent.{0, uP} η v) :
    ¬ S.isoClass.IsFiniteOrderDeterminantTwist η S.isoClass := by
  intro hSelf
  obtain ⟨P, hP⟩ := (IsoClass.hasSupercuspidalComponent_iff.{0, uP} S v).mp hsc
  have hI : (P.localComponent v).IsIrreducible := by
    obtain ⟨hI, _, _⟩ := hP
    exact hI
  obtain ⟨e⟩ :=
    P.nonempty_localComponent_equiv_of_finiteOrderDeterminantTwist P v η hSelf hI hI
  have hη : (η.finiteComponent v).toMonoidHom.comp GeneralLinear.determinant =
      (η.finiteLocalDeterminant (r + 1) v).toMonoidHom :=
    MonoidHom.ext fun g => (η.finiteLocalDeterminant_eq_finiteComponent_det (r + 1) v g).symm
  rw [hη] at e
  refine hLocal ⟨P, hP, ?_⟩
  exact (((P.localComponent v).heckeDeterminantTwist η).isoClass_eq_iff (P.localComponent v)).mpr
    ⟨((P.localComponent v).heckeDeterminantTwistRepresentationEquiv η).symm.trans e⟩

set_option maxHeartbeats 600000 in
/-- The spaced one-place Proposition 4.8 and the restricted cyclic lift give
the monomial cyclic transfer with the local twist condition at `Ps.v`. -/
theorem henniartMonomialCyclicTransferLocallyUnstableReduction :
    HenniartMonomialCyclicTransferLocallyUnstableReductionStatement.{uK, uW, uP} := by
  classical
  intro hProp hLift c hc h F E D L Lg _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
    _ _ _ _ _ hprime ξ r π hreg hconj hπ p _ K K' e χ χs K₀ P Ps he hD hLocal
  by_cases hED : ∀ x : E, ∃ d : D, algebraMap D L d = algebraMap E L x
  · exact monomialCyclicTransfer_of_forall_mem_range
      c F E D L h hProp hc Lg hprime ξ π hreg hconj hπ K K' e χ χs K₀ P Ps he hD hED
  · obtain ⟨hv, hsc, hscc⟩ :=
      auxiliaryPlace_supercuspidal_of_isWeakAutomorphicInductionOf.{uK, uP} hProp F D Lg ξ π hπ
        K K' e χ χs K₀ P Ps he hD
    let : Fact (Module.finrank F E).Prime := ⟨hprime⟩
    let : IsCyclic (E ≃ₐ[F] E) := isCyclic_of_prime_card (IsGalois.card_aut_eq_finrank F E)
    obtain ⟨η, hη⟩ := (HeckeCharacter.cyclicNormKernelCharacter.{0, 0} F E).1
    obtain ⟨S, rfl⟩ := π.exists_representative
    have hUnstable := (hLocal η hη).resolve_left hED S rfl
    have hξ : ξ.IsUnitary := HeckeConjugateInverse.isUnitary_of_isConjugateInverse ξ hconj
    have hCentral : HasUnitaryCentralCharacter S :=
      Automorphic.Unramified.hasUnitaryCentralCharacter_of_isWeakAutomorphicInductionOf S ξ hξ hπ
    obtain ⟨d, hdUnitary, hbc⟩ :=
      hLift F E hprime η hη Ps.v hv r S hCentral hsc hscc
        (not_isFiniteOrderDeterminantTwist_of_not_hasTwistStable η S Ps.v hsc hUnstable)
        (fun hPair => hUnstable hPair.2.1) D ξ hξ hπ
    let : IsGalois E L := IsGalois.tower_top_of_isGalois F E L
    let : IsGalois D L := IsGalois.tower_top_of_isGalois F D L
    let ι := (restrictionInclusion c F L E h).toMonoidHom
    let H := (restrictionInclusion c F L D h).toMonoidHom.range
    let I := inducedReciprocityRepresentation.{0, uW} c F D L h ξ
    obtain ⟨k, x, hx, hA, ⟨eA⟩⟩ :=
      exists_mackey_reciprocity_decomposition.{uW} c F E D L h ξ hreg hξ
    have hk : k = 1 := by
      have hone : ∀ q : DoubleCoset.Quotient (H : Set (RelativeWeilGroup c F L)) ι.range,
          q = DoubleCoset.mk H ι.range 1 := by
        intro q
        rw [← DoubleCoset.out_eq' q, DoubleCoset.eq]
        obtain ⟨a, ha, b, hb, hab⟩ :=
          exists_mul_eq_of_not_forall_mem_range c F E D L h hprime hED q.out
        exact ⟨a⁻¹, H.inv_mem ha, b⁻¹, ι.range.inv_mem hb, by rw [← hab]; group⟩
      have hcard := Nat.card_eq_of_bijective _ hx
      rw [Nat.card_eq_fintype_card, Fintype.card_fin] at hcard
      rw [hcard, Nat.card_eq_one_iff_unique]
      exact ⟨⟨fun q q' => (hone q).trans (hone q').symm⟩, ⟨DoubleCoset.mk H ι.range 1⟩⟩
    subst hk
    let A := fun i => mackeyReciprocityConstituent.{uW} c F E D L h ξ (x i)
    have hAconst : A = fun _ : Fin 1 => A 0 := funext fun i => by rw [Fin.fin_one_eq_zero i]
    let eSingle : FiniteRepresentation.Equiv (FiniteRepresentation.directSum A) (A 0) :=
      (congrArg (fun B => FiniteRepresentation.Equiv (FiniteRepresentation.directSum B) (A 0))
        hAconst).mpr (directSumConstFinOneEquiv (A 0))
    let e₀ : FiniteRepresentation.Equiv (FiniteRepresentation.restrict ι I) (A 0) :=
      eA.trans eSingle
    have hAssoc : IsWeaklyAssociatedIsobaric.{0, uW, uP} I
        (IsobaricData.ofCuspidal (PositiveRankCuspidalClass.ofFixedRank S.isoClass)) :=
      (isWeaklyAssociatedIsobaric_ofCuspidal_iff I S.isoClass).mpr
        (weakInductionAssociation.{0, uW, uP} c hc h F D L S.isoClass ξ hπ)
    have hRestrict := hAssoc.restrict_of_weakBaseChange localRelativeWeilMapTower h hbc
    have hdAssoc : IsWeaklyAssociatedClass.{0, uW, uP} (A 0) d :=
      (isWeaklyAssociatedIsobaric_ofCuspidal_iff (A 0) d).mp (hRestrict.of_equiv e₀)
    have hmap : (Finset.univ.val.map fun _ : Fin 1 => PositiveRankCuspidalClass.ofFixedRank d) =
        IsobaricData.ofCuspidal (PositiveRankCuspidalClass.ofFixedRank d) := rfl
    refine ⟨1, fun _ => PositiveRankCuspidalClass.ofFixedRank d, A, ?_, ⟨eA⟩, ?_, ?_⟩
    · intro i
      rw [Fin.fin_one_eq_zero i]
      exact ⟨(hA 0).1, (hA 0).2, hdAssoc⟩
    · rw [hmap]
      exact hdUnitary
    · rw [hmap]
      exact hbc

end Langlands.Global
