import Langlands.Automorphic.Unramified.PairFamilyArchimedeanGammaOrderStatement
import Langlands.Automorphic.Unramified.IsobaricWeakTransfer
import Langlands.Global.Arithmetic.HeckeCharacterNormKernel

/-!
# Euler factors of pairs under isobaric weak base change

Two isobaric weak base changes along a cyclic extension give a cofinite spherical
matching of the pairs of constituents. Over the base field the family includes one
copy of every pair for each power of the norm-kernel character. Over the extension
it includes every pair once. The matching holds for the ordinary and dual factors.
-/

noncomputable section

set_option autoImplicit false

universe uF uE uP uQ uV uW uA uB uC uD

namespace Langlands.Global.CuspidalPairFunctionalEquation

open Langlands.Automorphic

/-- Let `E/F` be cyclic with norm-kernel character `κ`. If `C` and `D` list the
constituents, with multiplicity, of weak base changes of the data listed by `A`
and `B`, respectively, then the family of pairs from `A × B` twisted by the
powers of `κ` and the family of pairs from `C × D` have cofinite spherical
matching. Each pair setup realizes its two indicated constituent classes. -/
def IsobaricWeakBaseChangePairMatchingStatement : Prop :=
  ∀ (F : Type uF) (E : Type uE) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [IsGalois F E] [IsCyclic (E ≃ₐ[F] E)]
    [CompactSpace (AdeleQuotient F)] [CompactSpace (AdeleQuotient E)]
    (A : Type uA) [Fintype A] (B : Type uB) [Fintype B]
    (C : Type uC) [Fintype C] (D : Type uD) [Fintype D]
    {ψ : HarmonicAnalysis.UnitaryAdditiveCharacter (Adeles F)}
    {ψE : HarmonicAnalysis.UnitaryAdditiveCharacter (Adeles E)}
    {r : A → ℕ} {t : B → ℕ} {m : C → ℕ} {n : D → ℕ}
    (κ : HeckeCharacter F), κ.HasNormKernel E →
    ∀ (a : (i : A) → CuspidalOperatorRealization.IsoClass F (r i))
      (b : (j : B) → CuspidalOperatorRealization.IsoClass F (t j))
      (c : (k : C) → CuspidalOperatorRealization.IsoClass E (m k))
      (d : (l : D) → CuspidalOperatorRealization.IsoClass E (n l))
      (P : (p : A × B) → AutomorphicTwistSetup.{uF, uP} ψ (r p.1) (t p.2))
      (Q : (q : C × D) → AutomorphicTwistSetup.{uE, uQ} ψE (m q.1) (n q.2)),
      (∀ p, (P p).T.isoClass = a p.1 ∧ (P p).T'.isoClass = b p.2) →
      (∀ q, (Q q).T.isoClass = c q.1 ∧ (Q q).T'.isoClass = d q.2) →
      IsobaricData.IsWeakBaseChangeOf.{uF, uE, uV, uW}
        (Finset.univ.val.map fun k => PositiveRankCuspidalClass.ofFixedRank (c k))
        (Finset.univ.val.map fun i => PositiveRankCuspidalClass.ofFixedRank (a i)) →
      IsobaricData.IsWeakBaseChangeOf.{uF, uE, uV, uW}
        (Finset.univ.val.map fun l => PositiveRankCuspidalClass.ofFixedRank (d l))
        (Finset.univ.val.map fun j => PositiveRankCuspidalClass.ofFixedRank (b j)) →
      CofiniteSphericalPairRankFamilyMatching
        (fun p : (A × B) × Fin (Module.finrank F E) => P p.1)
        (fun p => κ ^ (p.2 : ℕ)) Q

end Langlands.Global.CuspidalPairFunctionalEquation
