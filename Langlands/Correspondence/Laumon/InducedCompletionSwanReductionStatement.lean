import Langlands.Correspondence.Laumon.InducedCompletionSwan
import Langlands.Correspondence.Laumon.LadicSwanInduction
import Langlands.Correspondence.Laumon.InducedRestrictionSwan
import Langlands.Correspondence.Laumon.CoverPlaceDoubleCoset
import Langlands.Correspondence.Laumon.CoverCompletionInvariants
import Langlands.Correspondence.Laumon.CoverCompletionSwan

/-!
# Reduction of the Swan conductors of an induced representation at a closed point

`InducedCompletionSwanStatement` computes the Swan conductor at a closed point `x` of `X` of a
representation induced from the function field of a finite cover `f : Y → X` of curves. Its
proof combines five results, each stated in the Library:

1. the restriction of an induced representation to the decomposition group at `x` is the direct
   sum of Mackey summands indexed by the double cosets, and the Swan conductor is additive
   (`InducedRestrictionSwanStatement`; Serre, *Linear Representations of Finite Groups*, §7.3,
   Proposition 22);
2. the double cosets correspond to the closed points `y` above `x`, with representatives `s_y`
   whose places are those of given completion choices at the points `y`
   (`CoverPlaceDoubleCosetStatement`; Serre, *Local Fields*, II §3, Theorem 1);
3. the completion `E_y` of `K(Y)` at `y`, realized inside the separable closure of the
   completion `F` of `K(X)` at `x`, has ramification index `e_y`, residue degree
   `[κ(y) : κ(x)]` and different exponent `δ_y` over `F`
   (`CoverCompletionInvariantsStatement`; Serre, *Local Fields*, II §3 and III §4,
   Proposition 10);
4. the Swan conductor computed through `E_y` is the one computed through a completion choice at
   `y` (`CoverCompletionSwanStatement`);
5. the induction formula `sw(Ind V) = f (sw(V) + (δ + 1 − e) dim V)` for a finite extension of
   local fields (`LadicSwanInductionStatement`; Serre, *Local Fields*, VI §2, Proposition 4 and
   its corollary).

`InducedCompletionSwanReductionStatement` states that these five statements imply
`InducedCompletionSwanStatement`, at the universes in which the latter uses them.
-/

namespace Langlands.Henniart.Laumon

universe u v

/-- **Reduction of `InducedCompletionSwanStatement`.** The local induction formula
(`LadicSwanInductionStatement`), the Swan conductor of the restriction of an induced
representation (`InducedRestrictionSwanStatement`), the double cosets of the decomposition group
(`CoverPlaceDoubleCosetStatement`), the local invariants of the cover in the completion
(`CoverCompletionInvariantsStatement`) and the Swan conductor in the completion
(`CoverCompletionSwanStatement`) imply `InducedCompletionSwanStatement.{u, v}`. -/
def InducedCompletionSwanReductionStatement : Prop :=
  LadicSwanInductionStatement.{u, u, v} →
    InducedRestrictionSwanStatement.{u, u, u, u, u, v, u} →
      CoverPlaceDoubleCosetStatement.{u} →
        CoverCompletionInvariantsStatement.{u} →
          CoverCompletionSwanStatement.{u, v} →
            InducedCompletionSwanStatement.{u, v}

end Langlands.Henniart.Laumon
