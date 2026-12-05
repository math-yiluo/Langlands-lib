import Langlands.Automorphic.IsobaricLocalSupport
import Langlands.Automorphic.CuspidalAllLocalIrreduciblePresentationProof
import Langlands.Automorphic.CuspidalPresentationUniverse
import Langlands.Automorphic.AssociatedPresentationComparison
import Langlands.Representation.CuspidalSupport.AssociationReduction
import Langlands.Representation.Classification.SupercuspidalContragredientAux

/-!
# Local supports of isobaric data do not depend on the presentation universe

An irreducible local component of one spectral presentation of a cuspidal realization is
equivalent to the corresponding component of every presentation of it whose component there is
irreducible, whatever the carrier universes (`CuspidalSpectralPresentation.nonempty_localComponent_equiv`).
Every cuspidal realization has a presentation with factors in any prescribed universe whose
components are irreducible and admissible at every finite place
(`cuspidalAllLocalIrreduciblePresentationExistence`, `CuspidalSpectralPresentation.exists_small`).
So an irreducible local component attached through a presentation in one universe is attached
through a presentation in any other universe, and so is a local supercuspidal support of
isobaric data (`IsobaricData.HasLocalSupercuspidalSupport`), whose local components are
irreducible.
-/

noncomputable section

universe uF uP uQ uK uR uV

set_option autoImplicit false
set_option linter.style.haveILetI false
set_option linter.unusedSectionVars false

namespace Langlands.Automorphic

open Langlands.Global

variable {F : Type uF} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]

local instance supportUniverseRationalAddCommGroup (n : ℕ) :
    AddCommGroup (RationalInvariantFunctions F n) := Submodule.addCommGroup _
local instance supportUniverseContinuousAddCommGroup (n : ℕ) :
    AddCommGroup (ContinuousRationalFunctions F n) := Submodule.addCommGroup _
local instance supportUniverseSmoothAddCommGroup (n : ℕ) :
    AddCommGroup (FiniteSmoothRationalFunctions F n) := Submodule.addCommGroup _
local instance supportUniverseFormsAddCommGroup (n : ℕ) :
    AddCommGroup (AutomorphicForms F n) := Submodule.addCommGroup _
local instance supportUniverseSpaceAddCommGroup {n : ℕ} {v : FinitePlace F}
    (S : LocalRealization F n v) : AddCommGroup S.Space := Submodule.addCommGroup _

/-- Precomposition of an equivalence of representations with a homomorphism. -/
def representationEquivComp {G H : Type*} [Group G] [Group H]
    {V W : Type*} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    {ρ : Representation ℂ G V} {σ : Representation ℂ G W} (e : ρ.Equiv σ) (f : H →* G) :
    Representation.Equiv (ρ.comp f) (σ.comp f) :=
  Representation.Equiv.mk e.toLinearEquiv fun h => e.isIntertwining' (f h)

namespace CuspidalOperatorRealization.IsoClass

variable {r : ℕ}

/-- An irreducible local component attached to a cuspidal class through a presentation with
factors in one universe is attached through a presentation with factors in any universe. -/
theorem HasPadicLocalComponent.changeUniverse {c : IsoClass F r} {v : FinitePlace F}
    {p : ℕ} [Fact p.Prime] {hp : CompletionPadic.residuePrime v = p}
    {K : PadicField.{uK} p}
    {α : letI := (CompletionPadic.padicFieldAt v hp).algebra
      K.Carrier ≃ₐ[Padic p] (CompletionPadic.padicFieldAt v hp).Carrier}
    {ρ : letI := K.canonicalTopologicalData.topology
      SmoothRep.{0, uK, uR} ℂ (GeneralLinear (r + 1) K.Carrier)}
    (h : HasPadicLocalComponent.{uF, uP, uK, uR} c v hp K α ρ)
    (hρ : letI := K.canonicalTopologicalData.topology
      Representation.IsIrreducible ρ.representation) :
    HasPadicLocalComponent.{uF, uQ, uK, uR} c v hp K α ρ := by
  letI := (CompletionPadic.padicFieldAt v hp).algebra
  letI := K.canonicalTopologicalData.topology
  letI := (CompletionPadic.padicFieldAt v hp).canonicalTopologicalData.topology
  obtain ⟨S, P, hc, ⟨e⟩⟩ := h
  set φ := GeneralLinear.fieldEquiv (r + 1) α.toRingEquiv
    (VirtualRepresentation.PadicSupercuspidal.continuous_algEquiv
      K (CompletionPadic.padicFieldAt v hp) α)
    (VirtualRepresentation.PadicSupercuspidal.continuous_algEquiv
      (CompletionPadic.padicFieldAt v hp) K α.symm) with hφ
  have hPcomp : Representation.IsIrreducible
      ((P.localComponent v).representation.comp φ.toMonoidHom) :=
    (isIrreducible_iff_of_equiv e).mpr hρ
  have hP : (P.localComponent v).IsIrreducible :=
    (CuspidalSupport.isIrreducible_comp_mulEquiv_iff _ φ.toMulEquiv).mp hPcomp
  obtain ⟨Q, hQ⟩ := cuspidalAllLocalIrreduciblePresentationExistence.{uF, uP} F r S P
  obtain ⟨Q', hQ'⟩ := Q.exists_small.{uF, uF, uQ} hQ
  obtain ⟨f⟩ := Q'.nonempty_localComponent_equiv P v (hQ' v).1 hP
  exact ⟨S, Q', hc, ⟨(representationEquivComp f φ.toMonoidHom).trans e⟩⟩

end CuspidalOperatorRealization.IsoClass

namespace IsobaricData

/-- The local components entering a local supercuspidal support are irreducible. -/
theorem isIrreducible_of_isSupercuspidalSupport {p : ℕ} [Fact p.Prime]
    {K : PadicField.{uK} p} {n : ℕ}
    {ρ : letI := K.canonicalTopologicalData.topology
      SmoothRep.{0, uK, max uK uV} ℂ (GeneralLinear n K.Carrier)}
    {t : Multiset (Σ k : ℕ, Correspondence.SupercuspidalAutomorphicClass.{uK, uV} K k.succPNat)}
    (h : K.canonicalTopologicalData.IsSupercuspidalSupport ρ
      (t.map (Correspondence.supercuspidalSupportDatum K))) :
    letI := K.canonicalTopologicalData.topology
    Representation.IsIrreducible ρ.representation := by
  obtain ⟨_, _, _, _, _, _, hirr, _⟩ := h
  exact hirr

/-- A local supercuspidal support of isobaric data, attached through presentations with factors
in one universe, is attached through presentations with factors in any universe. -/
theorem HasLocalSupercuspidalSupport.changeUniverse {D : IsobaricData F} {v : FinitePlace F}
    {p : ℕ} [Fact p.Prime] {hp : CompletionPadic.residuePrime v = p}
    {K : PadicField.{uK} p}
    {α : letI := (CompletionPadic.padicFieldAt v hp).algebra
      K.Carrier ≃ₐ[Padic p] (CompletionPadic.padicFieldAt v hp).Carrier}
    {s : Multiset (Σ k : ℕ,
      Correspondence.SupercuspidalAutomorphicClass.{uK, uV} K k.succPNat)}
    (h : HasLocalSupercuspidalSupport.{uF, uP, uK, uV} D v hp K α s) :
    HasLocalSupercuspidalSupport.{uF, uQ, uK, uV} D v hp K α s := by
  obtain ⟨b, σ, hσ, ρ, t, hloc, hsupp, hs⟩ := h
  exact ⟨b, σ, hσ, ρ, t, fun j => (hloc j).changeUniverse
    (isIrreducible_of_isSupercuspidalSupport (hsupp j)), hsupp, hs⟩

end IsobaricData

end Langlands.Automorphic
