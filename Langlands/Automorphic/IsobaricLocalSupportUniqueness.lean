import Langlands.Automorphic.IsobaricSupportLattice
import Langlands.Combinatorics.FiniteOccurrenceMatching
import Langlands.Global.Factors.IsobaricFinitePlaceComparison
import Langlands.Representation.Classification.SupercuspidalSupportUniquenessProof

/-! # Uniqueness of the attached support of isobaric data

`IsobaricData.HasLocalSupercuspidalSupport D v hp K α s` attaches a local
supercuspidal support `s` to isobaric data `D` at a finite place `v`, through an
identification `α` of the p-adic field `K` with the completion at `v`. This file
proves that the attached support is unique: two such supports of the same datum,
at the same place and through the same `α`, are equal as multisets, also when the
global spectral presentations of the two attachments lie in different universes.

The local input is the uniqueness of supercuspidal support for irreducible
representations of `GL_n` (`glSupercuspidalSupportUniqueness`, Zelevinsky 1980,
Proposition 1.10). The global input is that an equivalence of cuspidal
realizations identifies the irreducible local components of their spectral
presentations (`nonempty_localComponent_equiv_of_equivalence`).
-/

set_option autoImplicit false

universe uF uK uV uP uQ uR uS

namespace Langlands.Automorphic

open Langlands.Global Langlands.Global.CompletionPadic
open Langlands.Correspondence Langlands.VirtualRepresentation.PadicSupercuspidal

variable {F : Type uF} [Field F] [NumberField F] [CompactSpace (AdeleQuotient F)]
  {v : FinitePlace F} {p : ℕ} [Fact p.Prime] {hp : residuePrime v = p} {K : PadicField.{uK} p}
  {α : letI := (padicFieldAt v hp).algebra; K.Carrier ≃ₐ[Padic p] (padicFieldAt v hp).Carrier}

namespace CuspidalOperatorRealization.IsoClass

/-- Two irreducible smooth representations `ρ` and `τ` of `GL_{r+1}(K)` attached
by `HasPadicLocalComponent` to the same cuspidal class at the same place, through
the same identification `α`, are equivalent. The two spectral presentations (universes
`uP`, `uQ`) and the two representation carriers (universes `uR`, `uS`) may lie in
independent universes. -/
theorem nonempty_equiv_of_hasPadicLocalComponent
    {r : ℕ} {a : CuspidalOperatorRealization.IsoClass F r}
    {ρ : letI := K.canonicalTopologicalData.topology
      SmoothRep.{0, uK, uR} ℂ (GeneralLinear (r + 1) K.Carrier)}
    {τ : letI := K.canonicalTopologicalData.topology
      SmoothRep.{0, uK, uS} ℂ (GeneralLinear (r + 1) K.Carrier)}
    (hρ : a.HasPadicLocalComponent.{uF, uP, uK, uR} v hp K α ρ)
    (hτ : a.HasPadicLocalComponent.{uF, uQ, uK, uS} v hp K α τ)
    (hiρ : letI := K.canonicalTopologicalData.topology; ρ.IsIrreducible)
    (hiτ : letI := K.canonicalTopologicalData.topology; τ.IsIrreducible) :
    letI := K.canonicalTopologicalData.topology
    Nonempty (ρ.representation.Equiv τ.representation) := by
  let := K.canonicalTopologicalData.topology
  let := (padicFieldAt v hp).canonicalTopologicalData.topology
  let := (padicFieldAt v hp).algebra
  obtain ⟨S, P, hSa, ⟨eρ⟩⟩ := hρ
  obtain ⟨T, Q, hTa, ⟨eτ⟩⟩ := hτ
  let := categoryLocalSpaceAddCommGroup (P.localComponent v)
  let := categoryLocalSpaceAddCommGroup (Q.localComponent v)
  let g := GeneralLinear.fieldEquiv (r + 1) α.toRingEquiv
    (continuous_algEquiv K (padicFieldAt v hp) α)
    (continuous_algEquiv (padicFieldAt v hp) K α.symm)
  have hP : (P.localComponent v).IsIrreducible :=
    (isIrreducible_comp_continuousMulEquiv_iff _ g).mp ((isIrreducible_iff_of_equiv eρ).mpr hiρ)
  have hQ : (Q.localComponent v).IsIrreducible :=
    (isIrreducible_comp_continuousMulEquiv_iff _ g).mp ((isIrreducible_iff_of_equiv eτ).mpr hiτ)
  obtain ⟨e⟩ := (S.isoClass_eq_iff T).mp (hSa.trans hTa.symm)
  obtain ⟨ev⟩ := P.nonempty_localComponent_equiv_of_equivalence Q e v hP hQ
  have ePull := SmoothRep.pullbackEquiv g ev
  exact ⟨eρ.symm.trans (ePull.trans eτ)⟩

end CuspidalOperatorRealization.IsoClass

namespace IsobaricData

/-- A representation with a supercuspidal support is irreducible: irreducibility is
one of the clauses of `IsSupercuspidalSupport`. -/
private theorem irreducible_of_support {n : ℕ}
    {ρ : letI := K.canonicalTopologicalData.topology
      SmoothRep.{0, uK, max uK uV} ℂ (GeneralLinear n K.Carrier)}
    {s : Multiset (K.canonicalTopologicalData.CuspidalDatum.{uV, uK})}
    (h : K.canonicalTopologicalData.IsSupercuspidalSupport ρ s) :
    letI := K.canonicalTopologicalData.topology
    ρ.IsIrreducible := by
  obtain ⟨_, _, _, _, _, _, hi, _⟩ := h
  exact hi

/-- The supports of local components attached to one positive-rank cuspidal class
are equal: the components are equivalent, and an irreducible representation of
`GL_n(K)` has a unique supercuspidal support. -/
private theorem eq_support_of_same_class
    {a b : PositiveRankCuspidalClass F} (hab : a = b)
    {ρ : letI := K.canonicalTopologicalData.topology
      SmoothRep.{0, uK, max uK uV} ℂ (GeneralLinear a.rank K.Carrier)}
    {τ : letI := K.canonicalTopologicalData.topology
      SmoothRep.{0, uK, max uK uV} ℂ (GeneralLinear b.rank K.Carrier)}
    (hρ : a.2.HasPadicLocalComponent.{uF, uP, uK, max uK uV} v hp K α ρ)
    (hτ : b.2.HasPadicLocalComponent.{uF, uQ, uK, max uK uV} v hp K α τ)
    {s t : Multiset (Σ k : ℕ, SupercuspidalAutomorphicClass.{uK, uV} K k.succPNat)}
    (hs : K.canonicalTopologicalData.IsSupercuspidalSupport ρ (s.map (supercuspidalSupportDatum K)))
    (ht : K.canonicalTopologicalData.IsSupercuspidalSupport τ (t.map (supercuspidalSupportDatum K))) :
    s = t := by
  subst b
  let := K.canonicalTopologicalData.topology
  have hiρ := irreducible_of_support hs
  have hiτ := irreducible_of_support ht
  obtain ⟨e⟩ := CuspidalOperatorRealization.IsoClass.nonempty_equiv_of_hasPadicLocalComponent
    hρ hτ hiρ hiτ
  apply Multiset.map_injective (supportDatumEquiv K).injective
  exact glSupercuspidalSupportUniqueness.{uV, uK} p K K.canonicalTopologicalData a.rank
    (Nat.succ_pos _) τ hiτ _ _ (hs.of_iso (SmoothRep.mkIso e)) ht

/-- Two local supercuspidal supports attached to the same isobaric datum `D` at the
same finite place `v`, through the same identification `α` of `K` with the
completion, are equal as multisets. The support does not depend on the enumeration
of the constituents of `D`, on the attached local components, or on the global
spectral presentations, whose universes `uP` and `uQ` may differ. -/
theorem HasLocalSupercuspidalSupport.eq {D : IsobaricData F}
    {s t : Multiset (Σ k : ℕ, SupercuspidalAutomorphicClass.{uK, uV} K k.succPNat)}
    (hs : D.HasLocalSupercuspidalSupport.{uF, uP, uK, uV} v hp K α s)
    (ht : D.HasLocalSupercuspidalSupport.{uF, uQ, uK, uV} v hp K α t) : s = t := by
  obtain ⟨k, a, ha, ρ, s', hρ, hs', rfl⟩ := hs
  obtain ⟨l, b, hb, τ, t', hτ, ht', rfl⟩ := ht
  have h : (List.ofFn a : Multiset (PositiveRankCuspidalClass F)) = List.ofFn b := by
    simpa only [Fin.univ_val_map] using ha.trans hb.symm
  obtain ⟨e, he⟩ := Combinatorics.exists_equiv_of_ofFn_multiset_eq a b h
  calc
    ∑ i, s' i = ∑ i, t' (e i) :=
      Finset.sum_congr rfl fun i _ => eq_support_of_same_class (he i) (hρ i) (hτ (e i))
        (hs' i) (ht' (e i))
    _ = ∑ i, t' i := e.sum_comp t'

end IsobaricData

end Langlands.Automorphic
