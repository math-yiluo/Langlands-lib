import Langlands.Automorphic.Unramified.RestrictedCyclicPrimeIsobaricLiftSplitOrUnstableStatement
import Langlands.Automorphic.Unramified.WeakBaseChangeSplitCentre
import Langlands.Automorphic.Unramified.CyclicInductionSupercuspidalReduction
import Langlands.Automorphic.Unramified.CuspidalSpectralArithmeticComapProof
import Langlands.Automorphic.Unramified.IsobaricWeakBaseChangeEquivarianceProof
import Langlands.Automorphic.ArithmeticComapUnitaryCentralCharacterProof
import Langlands.Automorphic.HeckeDeterminantTwistSupercuspidalProof
import Langlands.Automorphic.SupercuspidalComponentRepresentation
import Langlands.Automorphic.LocalDeterminantCharacter
import Langlands.Global.Arithmetic.CyclicFiniteLocalNormKernel
import Langlands.Global.Arithmetic.CyclicNormKernelUnramifiedOrderProof
import Langlands.Global.Factors.CuspidalUnitaryNormPowerTwist
import Langlands.TraceFormula.CyclicScalarLowerLocalTests
import Langlands.TraceFormula.CyclicStableCuspidalSpectralComparisonSplitCentre
import Langlands.TraceFormula.SigmaEllipticTwistedTraceCentralCharacterReduction

/-! # The two-place reduction for restricted cyclic lifting

Use the split or unstable supercuspidal place for cusp forms and the other supercuspidal
place for elliptic support. Apply the lower spherical fibre comparison after normalizing
the split centre. This leaves the three local sigma-lift inputs.
-/

noncomputable section

namespace Langlands.Automorphic.Unramified

open Langlands.BaseChange Langlands.TraceFormula
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.ClassFieldTheory.Global.RelativeWeilGroup
open Langlands.Automorphic.CuspidalOperatorRealization
open scoped NumberField TensorProduct Langlands.Global.AdelicFunctoriality.FiniteExtension

universe uF uE uV uW

set_option backward.isDefEq.respectTransparency false
set_option maxRecDepth 4096
set_option maxHeartbeats 400000
set_option synthInstance.maxHeartbeats 500000

private local instance restrictedLiftRationalGroup {F : Type uF} [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (RationalInvariantFunctions F n) := Submodule.addCommGroup _
private local instance restrictedLiftContinuousGroup {F : Type uF} [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (ContinuousRationalFunctions F n) := Submodule.addCommGroup _
private local instance restrictedLiftSmoothGroup {F : Type uF} [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (FiniteSmoothRationalFunctions F n) := Submodule.addCommGroup _
private local instance restrictedLiftFormsGroup {F : Type uF} [Field F] [NumberField F] (n : ℕ) :
    AddCommGroup (AutomorphicForms F n) := Submodule.addCommGroup _
private local instance restrictedLiftLocalGroup {F : Type uF} [Field F] [NumberField F] {n : ℕ}
    {v : FinitePlace F} (A : LocalRealization F n v) : AddCommGroup A.Space :=
  Submodule.addCommGroup _

/-- A common twist preserves the obstruction to an additional character self-twist. -/
private theorem untwist_selfEquiv {G : Type*} [Group G] {V W : Type*}
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {π : Representation ℂ G V} {ρ : Representation ℂ G W} (χ η : G →* ℂˣ)
    (e : ρ.Equiv (twist χ π)) (a : ρ.Equiv (twist η ρ)) :
    Nonempty (π.Equiv (twist η π)) := by
  have hcomm : twist η (twist χ π) = twist χ (twist η π) := by
    rw [twist_twist, twist_twist, mul_comm η χ]
  have b : Nonempty ((twist χ π).Equiv (twist χ (twist η π))) := by
    rw [← hcomm]
    exact ⟨e.symm.trans (a.trans (twistEquiv η e))⟩
  obtain ⟨b⟩ := b
  have c := twistEquiv χ⁻¹ b
  rw [twist_inv_twist, twist_inv_twist] at c
  exact ⟨c⟩

section Twist

variable {F : Type uF} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]

/-- A twist-stable presentation-free obstruction at one place survives a common twist. -/
private theorem not_selfTwist_heckeDeterminantTwist {r : ℕ} {S : CuspidalOperatorRealization F r}
    (P : CuspidalSpectralPresentation.{uF, uV} S) (χ η : HeckeCharacter F) (a : FinitePlace F)
    (hnot : ((P.localComponent a).heckeDeterminantTwist η).isoClass ≠
      (P.localComponent a).isoClass) :
    ¬ Nonempty (((P.heckeDeterminantTwist χ).localComponent a).representation.Equiv
      (twist ((η.finiteComponent a).toMonoidHom.comp GeneralLinear.determinant)
        ((P.heckeDeterminantTwist χ).localComponent a).representation)) := by
  rintro ⟨eqv⟩
  have he : (η.finiteLocalDeterminant (r + 1) a).toMonoidHom =
      (η.finiteComponent a).toMonoidHom.comp GeneralLinear.determinant :=
    MonoidHom.ext fun g => η.finiteLocalDeterminant_eq_finiteComponent_det (r + 1) a g
  rw [← he] at eqv
  have e : ((P.heckeDeterminantTwist χ).localComponent a).representation.Equiv
      (twist (χ.finiteLocalDeterminant (r + 1) a).toMonoidHom
        (P.localComponent a).representation) :=
    (P.heckeDeterminantTwistLocalComponentEquiv χ a).trans
      ((P.localComponent a).heckeDeterminantTwistRepresentationEquiv χ).symm
  obtain ⟨eqv'⟩ := untwist_selfEquiv _ _ e eqv
  exact hnot ((LocalRealization.isoClass_eq_iff _ _).mpr
    ⟨((P.localComponent a).heckeDeterminantTwistRepresentationEquiv η).symm.trans eqv'.symm⟩)

/-- An irreducible presentation is supercuspidal wherever the class has a supercuspidal
component. -/
private theorem isSupercuspidal_of_hasSupercuspidalComponent {r : ℕ}
    {S : CuspidalOperatorRealization F r} (P : CuspidalSpectralPresentation.{uF, uV} S)
    (hP : ∀ v, (P.localComponent v).IsIrreducible ∧ (P.localComponent v).IsAdmissible)
    (v : FinitePlace F) (hv : S.isoClass.HasSupercuspidalComponent.{uF, uV} v) :
    (P.localComponent v).IsSupercuspidal := by
  obtain ⟨Q, hQ⟩ := (IsoClass.hasSupercuspidalComponent_iff S v).mp hv
  exact hQ.of_isoClass_eq (Q.localComponent_isoClass_eq P v hQ.choose (hP v).1)

/-- Without a twist-stable supercuspidal component, a supercuspidal irreducible presentation
is not isomorphic to its twist. -/
private theorem isoClass_ne_of_not_twistStable {r : ℕ}
    {S : CuspidalOperatorRealization F r} (P : CuspidalSpectralPresentation.{uF, uV} S)
    (η : HeckeCharacter F) (a : FinitePlace F) (hsc : (P.localComponent a).IsSupercuspidal)
    (h : ¬ S.HasTwistStableSupercuspidalComponent.{uF, uV} η a) :
    ((P.localComponent a).heckeDeterminantTwist η).isoClass ≠ (P.localComponent a).isoClass :=
  fun heq => h ⟨P, hsc, heq⟩

end Twist

section SameUniverse

variable {F L : Type uF} [Field F] [NumberField F] [Field L] [NumberField L]
  [Algebra F L] [IsGalois F L]

/-- At a place with a single place above it, a character with norm kernel is trivial on the
local norms. -/
private theorem isNormTrivial_finiteComponent_unique
    [IsCyclic (L ≃ₐ[F] L)] {η : HeckeCharacter F} (hη : η.HasNormKernel L)
    (p : FinitePlace F) (q : FinitePlacesAbove L p) (hq : ∀ q', q' = q) :
    letI : Algebra (p.adicCompletion F) (LocalBaseChangeAlgebra F L (.inr p)) :=
      LocalBaseChangeAlgebra.algebra F L (.inr p)
    IsNormTrivial (LocalBaseChangeAlgebra F L (.inr p)) (η.finiteComponent p).toMonoidHom := by
  let : Algebra (p.adicCompletion F) (LocalBaseChangeAlgebra F L (.inr p)) :=
    LocalBaseChangeAlgebra.algebra F L (.inr p)
  let : q.1.asIdeal.LiesOver p.asIdeal := q.2
  let e := localPlaceAboveEquiv F L p q hq
  intro z
  change Units.map (Algebra.norm (p.adicCompletion F) :
    LocalBaseChangeAlgebra F L (.inr p) →* p.adicCompletion F) z ∈ (η.finiteComponent p).toMonoidHom.ker
  rw [HeckeCharacter.finiteComponent_ker_eq_localNorm p q.1 hη]
  refine ⟨Units.map e.toRingEquiv.toMonoidHom z, ?_⟩
  apply Units.ext
  exact Algebra.norm_eq_of_algEquiv e (z : LocalBaseChangeAlgebra F L (.inr p))

variable [CompactSpace (AdeleQuotient F)] [CompactSpace (AdeleQuotient L)]

omit [CompactSpace (AdeleQuotient L)] in
/-- The norm-trivial character `η_a` witnesses local twist instability at a place with a single
place above it, also after a common twist of the presentation. -/
private theorem exists_normTrivial_not_selfTwist [IsCyclic (L ≃ₐ[F] L)]
    {η : HeckeCharacter F} (hη : η.HasNormKernel L) {r : ℕ}
    {S : CuspidalOperatorRealization F r} (P : CuspidalSpectralPresentation.{uF, uV} S)
    (χ : HeckeCharacter F) (a : FinitePlace F) (hsc : (P.localComponent a).IsSupercuspidal)
    (hunstable : ∀ q : FinitePlacesAbove L a, (∀ q' : FinitePlacesAbove L a, q' = q) →
      ¬ S.HasTwistStableSupercuspidalComponent.{uF, uV} η a) :
    letI : Algebra (a.adicCompletion F) (LocalBaseChangeAlgebra F L (.inr a)) :=
      LocalBaseChangeAlgebra.algebra F L (.inr a)
    ∀ q : FinitePlacesAbove L a, (∀ q' : FinitePlacesAbove L a, q' = q) →
      ∃ κ : (a.adicCompletion F)ˣ →* ℂˣ,
        IsNormTrivial (LocalBaseChangeAlgebra F L (.inr a)) κ ∧
          ¬ Nonempty (((P.heckeDeterminantTwist χ).localComponent a).representation.Equiv
            (twist (κ.comp GeneralLinear.determinant)
              ((P.heckeDeterminantTwist χ).localComponent a).representation)) :=
  fun q hq => ⟨(η.finiteComponent a).toMonoidHom, isNormTrivial_finiteComponent_unique hη a q hq,
    not_selfTwist_heckeDeterminantTwist P χ η a
      (isoClass_ne_of_not_twistStable P η a hsc (hunstable q hq))⟩

omit [IsGalois F L] in
/-- A weak lift of a unitary twist untwists to a weak lift with unitary central character. -/
private theorem exists_lift_of_heckeDeterminantTwist {r : ℕ}
    {S : CuspidalOperatorRealization F r} (χ : HeckeCharacter F)
    (hχ : ∀ x, ‖(χ x : ℂ)‖ = 1) (T : CuspidalOperatorRealization L r)
    (hT : HasUnitaryCentralCharacter T)
    (hBC : IsoClass.IsWeakBaseChangeOf.{uF, uF, uV, uW} T.isoClass
      (S.heckeDeterminantTwist χ).isoClass) :
    ∃ T' : CuspidalOperatorRealization L r, HasUnitaryCentralCharacter T' ∧
      IsoClass.IsWeakBaseChangeOf.{uF, uF, uV, uW} T'.isoClass S.isoClass := by
  have h := CuspidalOperatorRealization.heckeDeterminantTwist_isWeakBaseChangeOf
    (T := T) (S := S.heckeDeterminantTwist χ) χ⁻¹ hBC
  rw [heckeDeterminantTwist_heckeDeterminantTwist_inv_cuspidal] at h
  refine ⟨T.heckeDeterminantTwist (χ⁻¹.normComp (L := L)), ?_, h⟩
  refine Langlands.TraceFormula.hasUnitaryCentralCharacter_heckeDeterminantTwist r hT _
    fun x => ?_
  show ‖(((χ (ideleClassNorm (K := F) x))⁻¹ : ℂˣ) : ℂ)‖ = 1
  rw [Units.val_inv_eq_inv_val, norm_inv, hχ, inv_one]

/-- Choose a presentation in the supplied universe and apply the two-place comparison in the
split-centre normalization. -/
theorem exists_splitOrUnstable_lift_sameUniverse
    (hExist : DiscreteSeriesSigmaLiftStatement.{uF, uF, uF, uW})
    (hSelf : SigmaLiftSelfPairLFactorStatement.{uF, uF, uF, uW})
    (hConverse : CuspidalSigmaLiftExistenceStatement.{uF, uF, uF, uW})
    (hp : (Module.finrank F L).Prime) (hinf : IsUnramifiedAtInfinitePlaces F L)
    (η : HeckeCharacter F) (hη : η.HasNormKernel L)
    {r : ℕ} (S : CuspidalOperatorRealization F r) (hS : HasUnitaryCentralCharacter S)
    (a b : FinitePlace F) (hab : a ≠ b)
    (ha : S.isoClass.HasSupercuspidalComponent.{uF, uV} a)
    (hb : S.isoClass.HasSupercuspidalComponent.{uF, uV} b)
    (hunstable : ∀ q : FinitePlacesAbove L a, (∀ q' : FinitePlacesAbove L a, q' = q) →
      ¬ S.HasTwistStableSupercuspidalComponent.{uF, uV} η a) :
    ∃ T : CuspidalOperatorRealization L r, HasUnitaryCentralCharacter T ∧
      IsoClass.IsWeakBaseChangeOf.{uF, uF, uV, uW} T.isoClass S.isoClass := by
  classical
  have : Fact (Module.finrank F L).Prime := ⟨hp⟩
  have : IsCyclic (L ≃ₐ[F] L) := isCyclic_of_prime_card (IsGalois.card_aut_eq_finrank F L)
  obtain ⟨σ, hgen⟩ := IsCyclic.exists_generator (α := L ≃ₐ[F] L)
  have hσ := isCyclicAlgebra_of_galois_generator σ hgen
  obtain ⟨B, hBI, hBA⟩ := cuspidalIrreducibleAdmissibleFiniteSliceExistence F r S
  obtain ⟨P₀, hP₀⟩ := S.exists_presentation_of_finiteSlice B hBI hBA
  obtain ⟨P, hP⟩ := CuspidalSpectralPresentation.exists_small.{uF, uF, uV} P₀ hP₀
  obtain ⟨t, hunitχ, hsplit⟩ := cuspidalUnitaryNormPowerTwist F r S hS
  generalize HeckeCharacter.normPower F ((t : ℂ) * Complex.I) = χ at hunitχ hsplit
  have hPn := P.heckeDeterminantTwist_hasIrreducibleAdmissibleComponents χ hP
  have hsa := isSupercuspidal_of_hasSupercuspidalComponent P hP a ha
  have hsb := isSupercuspidal_of_hasSupercuspidalComponent P hP b hb
  have htests := hasCyclicScalarDetectingFiniteTests F L r σ (Module.finrank F L)
    hExist hSelf hConverse hσ hp (P.heckeDeterminantTwist χ) (fun p => (hPn p).1) a b hab
    (heckeDeterminantTwistSupercuspidal F S P χ a hsa)
    (heckeDeterminantTwistSupercuspidal F S P χ b hsb)
    (exists_normTrivial_not_selfTwist hη P χ a hsa hunstable)
  obtain ⟨T, hT, hBC⟩ := cyclicScalarLiftOfMatchedFiniteTests F L r σ (Module.finrank F L)
    (S.heckeDeterminantTwist χ) (P.heckeDeterminantTwist χ) {a, b} hσ hp.two_le hinf hsplit
    hPn htests
  exact exists_lift_of_heckeDeterminantTwist χ hunitχ T hT hBC

end SameUniverse

/-- The three local sigma-lift inputs suffice for the four-universe restricted cyclic weak
lifting statement outside the non-split twist-stable case. -/
def RestrictedCyclicPrimeIsobaricLiftSplitOrUnstableReductionStatement : Prop :=
  DiscreteSeriesSigmaLiftStatement.{uF, uF, uF, uW} →
  SigmaLiftSelfPairLFactorStatement.{uF, uF, uF, uW} →
  CuspidalSigmaLiftExistenceStatement.{uF, uF, uF, uW} →
  RestrictedCyclicPrimeIsobaricLiftSplitOrUnstableStatement.{uF, uE, uV, uW}

/-- Choose the two roles using the negation of the non-split twist-stable pair. Replace the
extension by a field in the base universe, and transport the constructed lift back along the
extension-field isomorphism. -/
theorem restrictedCyclicPrimeIsobaricLiftSplitOrUnstableReduction :
    RestrictedCyclicPrimeIsobaricLiftSplitOrUnstableReductionStatement.{uF, uE, uV, uW} := by
  classical
  intro hExist hSelf hConverse F E _ _ _ _ _ _ _ _ _ _ hp η hη v hv r S hS hvSC hwSC _ hnot
    _ _ _ _ _ _ _
  obtain ⟨a, b, hab, ha, hb, hUnstableE⟩ : ∃ a b : FinitePlace F, a ≠ b ∧
      S.isoClass.HasSupercuspidalComponent.{uF, uV} a ∧
      S.isoClass.HasSupercuspidalComponent.{uF, uV} b ∧
      ((∀ q₁ q₂ : FinitePlacesAbove E a, q₁ = q₂) →
        ¬ S.HasTwistStableSupercuspidalComponent.{uF, uV} η a) := by
    rcases (not_isNonsplitTwistStablePair_iff E η S v).mp hnot with h | h | h | h
    · obtain ⟨q₁, q₂, hne⟩ := h
      exact ⟨v, _, hv, hvSC, hwSC, fun hq => (hne (hq q₁ q₂)).elim⟩
    · exact ⟨v, _, hv, hvSC, hwSC, fun _ => h⟩
    · obtain ⟨q₁, q₂, hne⟩ := h
      exact ⟨_, v, hv.symm, hwSC, hvSC, fun hq => (hne (hq q₁ q₂)).elim⟩
    · exact ⟨_, v, hv.symm, hwSC, hvSC, fun _ => h⟩
  have : FiniteDimensional F E := Module.finite_of_finrank_pos hp.pos
  obtain ⟨L, _, _, ⟨e⟩⟩ := HeckeCharacter.exists_algEquiv_baseUniverse F E
  have : NumberField L := NumberField.of_ringEquiv (K := E) (L := L) e.toRingEquiv
  have : IsGalois F L := IsGalois.of_algEquiv e
  have : CompactSpace (AdeleQuotient L) := adeleQuotientCompact L
  have hpL : (Module.finrank F L).Prime := e.toLinearEquiv.finrank_eq ▸ hp
  have hinf : IsUnramifiedAtInfinitePlaces F L :=
    ⟨fun z => NumberField.InfinitePlace.isUnramified_iff.mpr
      (Or.inr (NumberField.IsTotallyComplex.isComplex _))⟩
  have hηL : η.HasNormKernel L := by
    intro x
    rw [HeckeCharacter.range_ideleClassNorm_algEquiv e]
    exact hη x
  let place (q : FinitePlacesAbove E a) : FinitePlacesAbove L a :=
    ⟨finitePlaceEquiv e.toRingEquiv.symm q.1, by
      have := q.2
      exact HeckeCharacter.liesOver_finitePlaceEquiv_algEquiv e.symm a q.1⟩
  have hinj : Function.Injective place := fun _ _ h =>
    Subtype.ext ((finitePlaceEquiv e.toRingEquiv.symm).injective (congrArg Subtype.val h))
  have hUnstableL (q : FinitePlacesAbove L a) (hq : ∀ q', q' = q) :
      ¬ S.HasTwistStableSupercuspidalComponent.{uF, uV} η a :=
    hUnstableE fun q₁ q₂ => hinj ((hq (place q₁)).trans (hq (place q₂)).symm)
  obtain ⟨U, hU, hbase⟩ := exists_splitOrUnstable_lift_sameUniverse hExist hSelf hConverse
    hpL hinf η hηL S hS a b hab ha hb hUnstableL
  have hT := arithmeticComapUnitaryCentralCharacter E L e.toRingEquiv r U hU
  obtain ⟨s, t, hs, ht, hst⟩ := hbase
  have hst' := Langlands.Unramified.SpectralSystem.IsArithmeticWeakBaseChangeOf.reindex_of_comm
    (RingEquiv.refl F) e.symm.toRingEquiv (fun x => e.symm.commutes x) hst
  rw [← finitePlaceEquiv_symm, ← finitePlaceEquiv_symm, AlgEquiv.symm_toRingEquiv,
    RingEquiv.symm_symm, RingEquiv.symm_refl] at hst'
  have hs' := cuspidalSpectralArithmeticComap.{uF, uF, uV}
    F F (RingEquiv.refl F) r S.isoClass s hs
  rw [IsoClass.arithmeticComap_refl] at hs'
  have ht' := cuspidalSpectralArithmeticComap.{uE, uF, uW} E L e.toRingEquiv r U.isoClass t ht
  rw [CuspidalOperatorRealization.IsoClass.arithmeticComap_isoClass] at ht'
  have hbase' : IsoClass.IsWeakBaseChangeOf.{uF, uE, uV, uW}
      (U.arithmeticComap e.toRingEquiv).isoClass S.isoClass := by
    unfold IsoClass.IsWeakBaseChangeOf
    with_reducible_and_instances exact ⟨_, _, hs', ht', hst'⟩
  exact ⟨(U.arithmeticComap e.toRingEquiv).isoClass, IsobaricData.isUnitary_ofCuspidal.mpr
    ((U.arithmeticComap e.toRingEquiv).isUnitarizable_of_hasUnitaryCentralCharacter hT),
    (IsobaricData.isWeakBaseChangeOf_ofCuspidal_iff.{uF, uE, uV, uW} _ _).mpr hbase'⟩

end Langlands.Automorphic.Unramified
