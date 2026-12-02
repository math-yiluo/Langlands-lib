import Langlands.Automorphic.Unramified.PairFamilyArchimedeanGammaOrderStatement
import Langlands.Automorphic.Unramified.IsobaricWeakTransfer
import Langlands.Automorphic.RankOneHeckeRealization
import Langlands.Global.Arithmetic.HeckeCharacterNormKernel
import Mathlib.FieldTheory.Galois.Basic

/-!
# Euler matching of pairs with a Hecke character under isobaric weak base change

Statement only (no proof). Let `E/F` be a cyclic Galois extension of number fields, `κ` a Hecke
character of `F` whose kernel is the image of the idele-class norm, and `μ` a Hecke character of
`F`. Let `A` be an automorphic pair setup over `F` whose second realization is the rank-one
realization of `μ`, and `U i` (`i ∈ I`) finitely many pair setups over `E` whose second
realizations are the rank-one realization of `μ ∘ N_{E/F}`. If the isobaric sum of the first
realizations of the `U i` is a weak base change of the first realization of `A`, then the
`[E : F]` pairs `A` twisted by `κ^j` (`0 ≤ j < [E : F]`) and the pairs `U i` match cofinitely at
the spherical places, in the sense of `CofiniteSphericalPairRankFamilyMatching`. See the paired
Markdown.
-/

noncomputable section

set_option autoImplicit false

universe uF uE uP uQ uI uV uW

namespace Langlands.Global.CuspidalPairFunctionalEquation

open Langlands.Global.AdelicFunctoriality Langlands.Automorphic

/-- **Euler matching of twists by a Hecke character under isobaric weak base change.** Let `E/F`
be a cyclic Galois extension of number fields, `κ` a Hecke character of `F` vanishing exactly
on the image of the idele-class norm of `E`, and `μ` a Hecke character of `F`. Let `A` be a pair
setup over `F` with second realization in the class of `RankOneHecke.cuspidal μ`, and `U i`
(`i ∈ I`, finite) pair setups over `E` with second realizations in the class of
`RankOneHecke.cuspidal (μ ∘ N_{E/F})`. If the isobaric data of the first realizations of the
`U i` is a weak base change of the singleton of the first realization of `A`, then the family of
the `[E : F]` copies of `A`, the `j`-th twisted by `κ ^ j`, matches the family `U` cofinitely at
the spherical places. -/
def IsobaricWeakBaseChangeHeckePairMatchingStatement : Prop :=
  ∀ (F : Type uF) (E : Type uE) [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] [IsGalois F E] [IsCyclic (E ≃ₐ[F] E)] [CompactSpace (AdeleQuotient F)]
    [CompactSpace (AdeleQuotient E)] (I : Type uI) [Fintype I]
    {ψ : HarmonicAnalysis.UnitaryAdditiveCharacter (Adeles F)}
    {ψE : HarmonicAnalysis.UnitaryAdditiveCharacter (Adeles E)} {r : ℕ} {m : I → ℕ}
    (κ μ : HeckeCharacter F), κ.HasNormKernel E →
    ∀ (A : AutomorphicTwistSetup.{uF,uP} ψ r 0)
      (U : (i : I) → AutomorphicTwistSetup.{uE,uQ} ψE (m i) 0),
      A.T'.isoClass = (RankOneHecke.cuspidal μ).isoClass →
      (∀ i, (U i).T'.isoClass =
        (RankOneHecke.cuspidal (μ.comp (ideleClassNorm (K := F) (L := E)))).isoClass) →
      IsobaricData.IsWeakBaseChangeOf.{uF,uE,uV,uW}
          (Finset.univ.val.map fun i => PositiveRankCuspidalClass.ofFixedRank (U i).T.isoClass)
          (IsobaricData.ofCuspidal (PositiveRankCuspidalClass.ofFixedRank A.T.isoClass)) →
        CofiniteSphericalPairRankFamilyMatching (fun _ : Fin (Module.finrank F E) => A)
          (fun j => κ ^ (j : ℕ)) U

end Langlands.Global.CuspidalPairFunctionalEquation
