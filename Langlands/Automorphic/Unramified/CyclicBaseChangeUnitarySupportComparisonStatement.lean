import Langlands.Automorphic.IsobaricUnitarySupport
import Langlands.Automorphic.Unramified.CyclicStrongBaseChangeSupportStatement
import Langlands.Correspondence.HenniartCandidatePairBaseChangeStatement

/-! # Local lattice comparison for unitary supports of cyclically related isobaric data

Clause N′ of `Unramified.CyclicStrongBaseChangeSupportStatement` (the support form of
the strong lifting theorem of Arthur–Clozel, Chapter III, Theorem 5.1), in the
lattice form of `CyclicBaseChangeLocalSupportComparisonStatement`, restricted to local
supports all of whose classes are unitary and to extensions unramified at the
infinite places. Proposition definition only.
-/

noncomputable section

set_option autoImplicit false

universe uK uV uF uE uP uQ

namespace Langlands.Automorphic.IsobaricData

open Langlands.Henniart.Numerical Langlands.Correspondence
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Global.CompletionPadic

/-- Let `S` be a cyclic prime-degree step of p-adic fields with a weak cyclic base
change `Ch` certified by σ-lifts for every `σ ≠ 1`, and let `E/F` be a cyclic extension of number
fields of the same degree, unramified at the infinite places. For unitary isobaric
data `DE` over `E` weakly lifting `DF` over `F`, a finite place `v` of `F` with a
unique place `w` above it, identifications of the base and top fields of `S` with the
completions at `v` and `w` commuting with the completion map, and attached local
supports `sF` and `sE` all of whose classes are unitary, the lattice map of `Ch`
sends the lattice element of `sF` to that of `sE`. -/
def CyclicBaseChangeUnitarySupportComparisonStatement : Prop :=
  ∀ (p : ℕ) [Fact p.Prime] (S : CyclicPrimeStep.{uK} p) (Ch : CyclicBaseChangeMap.{uK, uV} S),
    IsWeakCyclicBaseChange S Ch →
    (∀ σ : S.Gal, σ ≠ 1 → BaseChange.IsSigmaLiftOnSupercuspidals S.embedding Ch σ) →
    ∀ (F : Type uF) (E : Type uE) [Field F] [NumberField F] [Field E] [NumberField E]
      [Algebra F E] [IsGalois F E] [IsCyclic (E ≃ₐ[F] E)] [IsUnramifiedAtInfinitePlaces F E]
      [CompactSpace (AdeleQuotient F)] [CompactSpace (AdeleQuotient E)],
      Module.finrank F E = S.degree →
      ∀ (DF : IsobaricData F) (DE : IsobaricData E),
        DF.IsUnitary → DE.IsUnitary → IsWeakBaseChangeOf.{uF, uE, uP, uQ} DE DF →
        ∀ (v : FinitePlace F) (w : FinitePlacesAbove E v),
          (∀ w' : FinitePlacesAbove E v, w' = w) →
          ∀ (hpF : residuePrime v = p) (hpE : residuePrime w.1 = p)
            (αF : letI := (padicFieldAt v hpF).algebra
              S.base.Carrier ≃ₐ[Padic p] (padicFieldAt v hpF).Carrier)
            (αE : letI := (padicFieldAt w.1 hpE).algebra
              S.top.Carrier ≃ₐ[Padic p] (padicFieldAt w.1 hpE).Carrier),
            (∀ x : S.base.Carrier,
              αE (S.embedding x) = FiniteExtension.completionMap v w.1 (αF x)) →
            ∀ (sF : Multiset (Σ r : ℕ, SupercuspidalAutomorphicClass.{uK, uV} S.base r.succPNat))
              (sE : Multiset (Σ r : ℕ, SupercuspidalAutomorphicClass.{uK, uV} S.top r.succPNat)),
              DF.HasLocalSupercuspidalSupport.{uF, uP, uK, uV} v hpF S.base αF sF →
              DE.HasLocalSupercuspidalSupport.{uE, uQ, uK, uV} w.1 hpE S.top αE sE →
              IsUnitarySupport S.base sF → IsUnitarySupport S.top sE →
              cyclicBaseChangeLatticeMap S Ch (localSupportLattice S.base sF) =
                localSupportLattice S.top sE

end Langlands.Automorphic.IsobaricData
