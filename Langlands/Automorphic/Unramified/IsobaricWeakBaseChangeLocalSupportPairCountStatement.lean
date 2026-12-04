import Langlands.Automorphic.IsobaricUnitarySupport
import Langlands.Automorphic.Unramified.IsobaricWeakTransfer
import Langlands.Correspondence.SupercuspidalOperationRealization
import Langlands.Global.Factors.RelativeWeilLocalEulerBridge
import Langlands.Global.HeckeCharacterNormKernel
import Langlands.HarmonicAnalysis.ConductorTransport

/-!
# Pair count of local supercuspidal supports under isobaric weak base change

At a finite place `v` with a single place `w` above it in a cyclic extension `E/F` of
number fields, and for a Hecke character `κ` of `F` whose kernel is the norm group of
`E`, the number of triples `(x, y, i)` with `x` in the local supercuspidal support of
one unitary isobaric datum over `F`, `y` in that of another, `0 ≤ i < [E : F]` and
`x ⊗ κ_v^i ≅ y`, equals the number of equal pairs in the supports of their weak base
changes at `w`, all counted with multiplicity, when all four supports consist of unitary
supercuspidal classes. Proposition definition only.
-/

noncomputable section

set_option autoImplicit false

universe uK uV uF uE uP uQ

namespace Langlands.Automorphic.Unramified

open Langlands.Correspondence
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Global.CompletionPadic
open scoped Classical

/-- Let `E/F` be a cyclic extension of number fields, `A` and `B` unitary isobaric data
over `F` with unitary weak base changes `C` and `D` over `E`, and `v` a finite place
of `F` with a unique place `w` above it. Identify p-adic fields `KF` and `KE` with the
completions at `v` and `w`, and let `sA`, `sB`, `sC`, `sD` be attached local
supercuspidal supports of `A`, `B` at `v` and of `C`, `D` at `w`, all of whose classes
are unitary. Let `κ` be a Hecke character of `F` with kernel the norm group of `E`,
and for `i < [E : F]` let `χ i` be the local component of `κ ^ i` at `v`, transported
to a quasicharacter of `KF` along `αF`. Then the sum over `i` of the number of pairs
`(x, y)` in `sA × sB` with `x ⊗ (χ i ∘ det) ≅ y` equals the number of pairs `(x', y')`
in `sC × sD` with `x' = y'`, counted with multiplicity. -/
def IsobaricWeakBaseChangeLocalSupportPairCountStatement : Prop :=
  ∀ (F : Type uF) (E : Type uE) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [IsGalois F E] [IsCyclic (E ≃ₐ[F] E)]
    [CompactSpace (AdeleQuotient F)] [CompactSpace (AdeleQuotient E)]
    (A B : IsobaricData F) (C D : IsobaricData E),
    A.IsUnitary → B.IsUnitary → C.IsUnitary → D.IsUnitary →
    C.IsWeakBaseChangeOf.{uF, uE, uP, uQ} A → D.IsWeakBaseChangeOf.{uF, uE, uP, uQ} B →
    ∀ (v : FinitePlace F) (w : FinitePlacesAbove E v),
      (∀ w' : FinitePlacesAbove E v, w' = w) →
      ∀ (p : ℕ) [Fact p.Prime] (KF KE : PadicField.{uK} p)
        (hpF : residuePrime v = p) (hpE : residuePrime w.1 = p)
        (αF : letI := (padicFieldAt v hpF).algebra
          KF.Carrier ≃ₐ[Padic p] (padicFieldAt v hpF).Carrier)
        (αE : letI := (padicFieldAt w.1 hpE).algebra
          KE.Carrier ≃ₐ[Padic p] (padicFieldAt w.1 hpE).Carrier)
        (sA sB : Multiset (Σ r : ℕ, SupercuspidalAutomorphicClass.{uK, uV} KF r.succPNat))
        (sC sD : Multiset (Σ r : ℕ, SupercuspidalAutomorphicClass.{uK, uV} KE r.succPNat)),
        A.HasLocalSupercuspidalSupport.{uF, uP, uK, uV} v hpF KF αF sA →
        B.HasLocalSupercuspidalSupport.{uF, uP, uK, uV} v hpF KF αF sB →
        C.HasLocalSupercuspidalSupport.{uE, uQ, uK, uV} w.1 hpE KE αE sC →
        D.HasLocalSupercuspidalSupport.{uE, uQ, uK, uV} w.1 hpE KE αE sD →
        IsobaricData.IsUnitarySupport KF sA → IsobaricData.IsUnitarySupport KF sB →
        IsobaricData.IsUnitarySupport KE sC → IsobaricData.IsUnitarySupport KE sD →
        ∀ κ : HeckeCharacter F, κ.HasNormKernel E →
          let χ : Fin (Module.finrank F E) → QuasiCharacter KF := fun i =>
            letI := (padicFieldAt v hpF).algebra
            PadicField.ConductorTransport.quasicharacter (padicFieldAt v hpF) KF αF.symm
              (quasicharacterAt v hpF ((κ ^ (i : ℕ)).finiteComponent v))
          (∑ i : Fin (Module.finrank F E),
              ((sA.map fun x => (⟨x.1, supercuspidalTwist KF (χ i) x.2⟩ :
                  Σ r : ℕ, SupercuspidalAutomorphicClass.{uK, uV} KF r.succPNat)).map
                fun x => (sB.count x : ℤ)).sum) =
            (sC.map fun x => (sD.count x : ℤ)).sum

end Langlands.Automorphic.Unramified
