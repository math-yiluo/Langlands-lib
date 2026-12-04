import Langlands.Automorphic.Unramified.RestrictedCyclicStableDescentStatement
import Langlands.TraceFormula.CyclicStableCuspidalDescentAtNonsplitPlacesStatement
import Langlands.TraceFormula.CyclicStableCuspidalDescentAtNonsplitPlacesProof
import Langlands.Automorphic.Unramified.CyclicInductionSupercuspidalReduction
import Langlands.Automorphic.CuspidalAllLocalIrreduciblePresentationProof
import Langlands.Automorphic.CuspidalPresentationUniverse
import Langlands.Automorphic.AssociatedPresentationComparison
import Langlands.Automorphic.ArithmeticComapSupercuspidalComponentProof
import Langlands.Automorphic.ArithmeticComapUnitaryCentralCharacterProof
import Langlands.Automorphic.Unramified.IsobaricWeakBaseChangeEquivarianceProof
import Langlands.Global.AdeleQuotientCompactProof
import Langlands.Global.Arithmetic.CyclicNormKernelUnramifiedOrderProof

/-!
# Restricted cyclic stable descent from the local matching of cusp forms

`RestrictedCyclicStableDescentStatement` (Arthur–Clozel 1989, Chapter III, Theorem 4.2(d),
existence clause, for cusps supercuspidal at a conjugate pair of non-split places of a CM
field) follows from the local matching of cusp forms for a `σ`-stable supercuspidal
representation, `TwistedSupercuspidalCuspFormMatchingStatement`. The module states this
implication as `RestrictedCyclicStableDescentReductionStatement` and proves it
(`restrictedCyclicStableDescentReduction`) by applying the two-place descent
`cyclicStableCuspidalDescentAtNonsplitPlacesReduction` to the given place and its complex
conjugate, after moving the extension into the universe of the base field. See the paired
Markdown.
-/

noncomputable section

set_option autoImplicit false

universe uF uE uV uW

namespace Langlands.Automorphic.Unramified

open Langlands.BaseChange Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.TraceFormula
open Langlands.ClassFieldTheory.Global.RelativeWeilGroup (HasUnitaryCentralCharacter)
open Langlands.Unramified
open CuspidalOperatorRealization

/-- **Restricted stable descent from the local matching of cusp forms.** The matching of cusp
forms for a `σ`-stable irreducible supercuspidal representation of `GL_n` of a cyclic extension
of nonarchimedean local fields of characteristic zero, with both fields and the representation
space in the universe `uF` of the base number field, implies the restricted cyclic stable
descent `RestrictedCyclicStableDescentStatement` at independent universes `uF`, `uE`, `uV`,
`uW`. -/
def RestrictedCyclicStableDescentReductionStatement : Prop :=
  TwistedSupercuspidalCuspFormMatchingStatement.{uF, uF, uF} →
    RestrictedCyclicStableDescentStatement.{uF, uE, uV, uW}

/-- A cuspidal realization whose class has supercuspidal components at two finite places has a
single spectral presentation in the universe `uW` whose local components at both places are
supercuspidal. -/
private theorem exists_presentation_supercuspidal_pair
    {E : Type uE} [Field E] [NumberField E] [CompactSpace (AdeleQuotient E)] {r : ℕ}
    (T : CuspidalOperatorRealization E r) (w z : FinitePlace E)
    (hw : T.isoClass.HasSupercuspidalComponent.{uE, uW} w)
    (hz : T.isoClass.HasSupercuspidalComponent.{uE, uW} z) :
    ∃ P : CuspidalSpectralPresentation.{uE, uW} T,
      (P.localComponent w).IsSupercuspidal ∧ (P.localComponent z).IsSupercuspidal := by
  obtain ⟨P₀, hP₀⟩ := (IsoClass.hasSupercuspidalComponent_iff T w).mp hw
  obtain ⟨Q, hQ⟩ := (IsoClass.hasSupercuspidalComponent_iff T z).mp hz
  obtain ⟨P₁, hP₁⟩ := cuspidalAllLocalIrreduciblePresentationExistence E r T P₀
  obtain ⟨P, hP⟩ := P₁.exists_small hP₁
  exact ⟨P, hP₀.of_isoClass_eq (P₀.localComponent_isoClass_eq P w hP₀.choose (hP w).1),
    hQ.of_isoClass_eq (Q.localComponent_isoClass_eq P z hQ.choose (hP z).1)⟩

set_option maxHeartbeats 1500000 in
/-- Transport the extension into the base universe, keeping both non-split places
and their supercuspidal components. Transport the resulting weak base change back. -/
theorem exists_unitaryCuspidalDescent_of_twoNonsplitPlaces
    (hDescent : CyclicStableCuspidalDescentAtNonsplitPlacesStatement.{uF, uV, uW})
    {F : Type uF} {E : Type uE} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [IsUnramifiedAtInfinitePlaces F E]
    [CompactSpace (AdeleQuotient F)] [CompactSpace (AdeleQuotient E)]
    (σ : E ≃ₐ[F] E) {l : ℕ} (hl : l.Prime) (hcyc : IsCyclicAlgebra σ l)
    (v : FinitePlace F) (w : FinitePlacesAbove E v) (hw : ∀ q, q = w)
    (v' : FinitePlace F) (w' : FinitePlacesAbove E v') (hv' : v' ≠ v) (hw' : ∀ q, q = w')
    {r : ℕ} (T : CuspidalOperatorRealization E r)
    (P : CuspidalSpectralPresentation.{uE, uW} T)
    (hT : HasUnitaryCentralCharacter T) (hstab : T.isoClass.IsGaloisStable σ)
    (hsc : (P.localComponent w.1).IsSupercuspidal)
    (hsc' : (P.localComponent w'.1).IsSupercuspidal) :
    ∃ S : CuspidalOperatorRealization F r, HasUnitaryCentralCharacter S ∧
      IsoClass.IsWeakBaseChangeOf.{uF, uE, uV, uW} T.isoClass S.isoClass := by
  have : Module.Finite F E := hcyc.1
  obtain ⟨E', _, _, ⟨e⟩⟩ := HeckeCharacter.exists_algEquiv_baseUniverse F E
  have : NumberField E' := NumberField.of_ringEquiv (K := E) (L := E') e.toRingEquiv
  have : CompactSpace (AdeleQuotient E') := adeleQuotientCompact E'
  have : IsUnramifiedAtInfinitePlaces F E' := ⟨fun q => by
    obtain ⟨p, rfl⟩ := (infinitePlaceEquiv e.toRingEquiv.symm).surjective q
    exact (p.isUnramified F).comap_algHom e.symm.toAlgHom⟩
  let σ' := e.autCongr σ
  have hcyc' : IsCyclicAlgebra σ' l := by
    refine ⟨Module.Finite.of_surjective e.toLinearMap e.surjective,
      e.symm.toLinearEquiv.finrank_eq.trans hcyc.2.1, inferInstance,
      (e.autCongr.orderOf_eq σ).trans hcyc.2.2.2.1, ?_⟩
    intro x hx
    have hfixed : σ (e.symm x) = e.symm x := by
      apply e.injective
      rw [e.apply_symm_apply]
      exact hx
    obtain ⟨a, ha⟩ := hcyc.2.2.2.2 _ hfixed
    exact ⟨a, by rw [← e.commutes, ha, e.apply_symm_apply]⟩
  let place {p : FinitePlace F} (z : FinitePlacesAbove E p) : FinitePlacesAbove E' p :=
    ⟨finitePlaceEquiv e.toRingEquiv.symm z.1, by
      have := z.2
      exact HeckeCharacter.liesOver_finitePlaceEquiv_algEquiv e.symm p z.1⟩
  have place_back {p : FinitePlace F} (z : FinitePlacesAbove E p) :
      finitePlaceEquiv e.toRingEquiv (place z).1 = z.1 := by
    change finitePlaceEquiv e.toRingEquiv (finitePlaceEquiv e.toRingEquiv.symm z.1) = z.1
    rw [finitePlaceEquiv_symm, Equiv.apply_symm_apply]
  have place_unique {p : FinitePlace F} {z : FinitePlacesAbove E p}
      (hz : ∀ y : FinitePlacesAbove E p, y = z) (q : FinitePlacesAbove E' p) : q = place z := by
    have := q.2
    let y : FinitePlacesAbove E p := ⟨finitePlaceEquiv e.toRingEquiv q.1,
      HeckeCharacter.liesOver_finitePlaceEquiv_algEquiv e p q.1⟩
    apply Subtype.ext
    apply (finitePlaceEquiv e.toRingEquiv).injective
    exact (congrArg Subtype.val (hz y)).trans (place_back z).symm
  let T' := T.arithmeticComap e.toRingEquiv.symm
  let P' := P.arithmeticComap e.toRingEquiv.symm
  have hunit' := arithmeticComapUnitaryCentralCharacter E' E e.toRingEquiv.symm r T hT
  have hstab' : T'.isoClass.IsGaloisStable σ' := by
    have htransport : IsoClass.IsArithmeticTransport e.toRingEquiv T.isoClass T'.isoClass :=
      IsoClass.isArithmeticTransport_arithmeticComap_symm _ _
    have hcomp : (e.toRingEquiv.symm.trans σ.toRingEquiv).trans e.toRingEquiv =
        σ'.toRingEquiv := by ext x; rfl
    change IsoClass.IsArithmeticTransport σ'.toRingEquiv _ _
    rw [← hcomp]
    exact (htransport.symm.trans hstab).trans htransport
  have hsuper {p : FinitePlace F} (z : FinitePlacesAbove E p)
      (hz : (P.localComponent z.1).IsSupercuspidal) :
      (P'.localComponent (place z).1).IsSupercuspidal :=
    P.arithmeticComap_localComponent_isSupercuspidal e.toRingEquiv.symm z.1 hz
  obtain ⟨S, hS, s, t, hs, ht, hst⟩ :=
    hDescent F E' σ' l hl hcyc' v (place w) (place_unique hw) v' (place w') hv'
      (place_unique hw') r T' P' hunit' hstab' (hsuper w hsc) (hsuper w' hsc')
  have hst' := SpectralSystem.IsArithmeticWeakBaseChangeOf.reindex_of_comm
    (RingEquiv.refl F) e.symm.toRingEquiv (fun x => e.symm.commutes x) hst
  rw [← finitePlaceEquiv_symm, ← finitePlaceEquiv_symm, AlgEquiv.symm_toRingEquiv,
    RingEquiv.symm_symm, RingEquiv.symm_refl] at hst'
  have hs' := cuspidalSpectralArithmeticComap.{uF, uF, uV}
    F F (RingEquiv.refl F) r S.isoClass s hs
  rw [IsoClass.arithmeticComap_refl] at hs'
  have ht' := cuspidalSpectralArithmeticComap.{uE, uF, uW}
    E E' e.toRingEquiv r T'.isoClass t ht
  change IsoClass.HasSpectralSystem ((T.isoClass.arithmeticComap e.toRingEquiv.symm).arithmeticComap
    e.toRingEquiv) (t.reindex (finitePlaceEquiv e.toRingEquiv)) at ht'
  rw [IsoClass.arithmeticComap_arithmeticComap_symm] at ht'
  exact ⟨S, hS, _, _, hs', ht', hst'⟩

/-- The two-place descent supplies a unitary descent for the CM conjugate pair. -/
theorem exists_restrictedCyclicStableDescent
    (hDescent : CyclicStableCuspidalDescentAtNonsplitPlacesStatement.{uF, uV, uW})
    {F : Type uF} {E : Type uE} [Field F] [NumberField F] [NumberField.IsCMField F]
    [Field E] [NumberField E] [Algebra F E] [IsGalois F E]
    [CompactSpace (AdeleQuotient F)] [CompactSpace (AdeleQuotient E)]
    (hprime : (Module.finrank F E).Prime)
    (v : FinitePlace F) (hv : v ≠ Harris.conjPlace F v)
    (w : FinitePlacesAbove E v) (wc : FinitePlacesAbove E (Harris.conjPlace F v))
    (hw : ∀ q, q = w) (hwc : ∀ q, q = wc)
    {r : ℕ} (T : CuspidalOperatorRealization E r) (hT : HasUnitaryCentralCharacter T)
    (hs : T.isoClass.HasSupercuspidalComponent.{uE, uW} w.1)
    (hsc : T.isoClass.HasSupercuspidalComponent.{uE, uW} wc.1)
    (hstable : ∀ σ : E ≃ₐ[F] E, T.isoClass.IsGaloisStable σ) :
    ∃ S : CuspidalOperatorRealization F r, HasUnitaryCentralCharacter S ∧
      IsoClass.IsWeakBaseChangeOf.{uF, uE, uV, uW} T.isoClass S.isoClass := by
  have : Fact (Module.finrank F E).Prime := ⟨hprime⟩
  have : IsCyclic (E ≃ₐ[F] E) :=
    isCyclic_of_prime_card (IsGalois.card_aut_eq_finrank F E)
  have : IsUnramifiedAtInfinitePlaces F E :=
    ⟨fun _ => NumberField.InfinitePlace.isUnramified_iff.mpr
      (Or.inr (NumberField.IsTotallyComplex.isComplex _))⟩
  obtain ⟨σ, hσ⟩ := IsCyclic.exists_generator (α := E ≃ₐ[F] E)
  obtain ⟨P, hp, hpc⟩ := exists_presentation_supercuspidal_pair T w.1 wc.1 hs hsc
  exact exists_unitaryCuspidalDescent_of_twoNonsplitPlaces hDescent σ hprime
    (isCyclicAlgebra_of_galois_generator σ hσ)
    v w hw (Harris.conjPlace F v) wc (Ne.symm hv) hwc T P hT (hstable σ) hp hpc

/-- The non-split two-place descent implies the restricted descent for CM fields
with independent field and presentation universes. -/
theorem restrictedCyclicStableDescent_of_twoNonsplitPlaces
    (hDescent : CyclicStableCuspidalDescentAtNonsplitPlacesStatement.{uF, uV, uW}) :
    RestrictedCyclicStableDescentStatement.{uF, uE, uV, uW} := by
  intro F E _ _ _ _ _ _ _ _ _ _ hprime v hv w wc hw hwc r T hT hs hsc hstable
  obtain ⟨S, _, hbc⟩ := exists_restrictedCyclicStableDescent hDescent
    hprime v hv w wc hw hwc T hT hs hsc hstable
  exact ⟨S.isoClass, hbc⟩

/-- The local matching of cusp forms implies the restricted cyclic stable descent: compose the
two-place descent `cyclicStableCuspidalDescentAtNonsplitPlacesReduction` with
`restrictedCyclicStableDescent_of_twoNonsplitPlaces`. -/
theorem restrictedCyclicStableDescentReduction :
    RestrictedCyclicStableDescentReductionStatement.{uF, uE, uV, uW} := fun hCusp =>
  restrictedCyclicStableDescent_of_twoNonsplitPlaces
    (cyclicStableCuspidalDescentAtNonsplitPlacesReduction.{uF, uV, uW} hCusp)

end Langlands.Automorphic.Unramified
