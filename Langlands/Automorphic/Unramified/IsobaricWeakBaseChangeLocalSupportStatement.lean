import Langlands.Automorphic.IsobaricUnitarySupport
import Langlands.Automorphic.Unramified.IsobaricWeakTransfer

/-!
# Local supercuspidal supports under isobaric weak base change

At a finite place with a single place above it in a cyclic extension of number fields,
equality of the local supercuspidal supports of two unitary isobaric data implies
equality of the local supercuspidal supports of their weak base changes, when all four
supports consist of unitary supercuspidal classes. Proposition definition only.
-/

noncomputable section

set_option autoImplicit false

universe uK uV uF uE uP uQ

namespace Langlands.Automorphic.Unramified

open Langlands.Correspondence
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.Global.CompletionPadic

/-- Let `E/F` be a cyclic extension of number fields, `A` and `B` unitary isobaric data
over `F` with unitary weak base changes `C` and `D` over `E`, and `v` a finite place
of `F` with a unique place `w` above it. Identify p-adic fields `KF` and `KE` with the
completions at `v` and `w`, and let `sA`, `sB`, `sC`, `sD` be attached local
supercuspidal supports of `A`, `B` at `v` and of `C`, `D` at `w`, all of whose classes
are unitary. If `sA = sB`, then `sC = sD`. -/
def IsobaricWeakBaseChangeLocalSupportStatement : Prop :=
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
        sA = sB → sC = sD

end Langlands.Automorphic.Unramified
