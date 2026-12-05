import Langlands.Automorphic.Unramified.IsobaricWeakBaseChangeLocalSupportPairCountProof
import Langlands.Automorphic.Unramified.IsobaricWeakBaseChangeLocalSupportStatement
import Langlands.Automorphic.Unramified.LocalConstituentPairCount

/-! # Local supercuspidal supports under isobaric weak base change

The proof of `IsobaricWeakBaseChangeLocalSupportStatement` from the pair count
`IsobaricWeakBaseChangeLocalSupportPairCountStatement`: when the supports over the base
field agree, the three pair counts over the extension that compare `sC` with `sC`, `sC`
with `sD`, and `sD` with `sD` are equal, and the positivity of the counting form gives
`sC = sD`.
-/

noncomputable section

set_option autoImplicit false

universe uK uV uF uE uP uQ

namespace Langlands.Automorphic.Unramified

open Langlands.Global
open scoped Classical

/-- The pair count of local supercuspidal supports implies their comparison. -/
theorem isobaricWeakBaseChangeLocalSupport_of_pairCount
    (hCount : IsobaricWeakBaseChangeLocalSupportPairCountStatement.{uK, uV, uF, uE, uP, uQ}) :
    IsobaricWeakBaseChangeLocalSupportStatement.{uK, uV, uF, uE, uP, uQ} := by
  intro F E _ _ _ _ _ _ _ _ _ A B C D hA hB hC hD hCA hDB v w hw p _ KF KE hpF hpE αF αE
    sA sB sC sD hsA hsB hsC hsD huA huB huC huD hAB
  obtain ⟨κ, hκ⟩ := (HeckeCharacter.cyclicNormKernelCharacter F E).1
  have hCC := hCount F E A A C C hA hA hC hC hCA hCA v w hw p KF KE hpF hpE αF αE
    sA sA sC sC hsA hsA hsC hsC huA huA huC huC κ hκ
  have hCD := hCount F E A B C D hA hB hC hD hCA hDB v w hw p KF KE hpF hpE αF αE
    sA sB sC sD hsA hsB hsC hsD huA huB huC huD κ hκ
  have hDD := hCount F E B B D D hB hB hD hD hDB hDB v w hw p KF KE hpF hpE αF αE
    sB sB sD sD hsB hsB hsD hsD huB huB huD huD κ hκ
  subst hAB
  apply eq_of_countLocalConstituentPairs
  · exact hCC.symm.trans hCD
  · exact hDD.symm.trans hCD

/-- At a finite place with a single place above it in a cyclic extension, equal local
supercuspidal supports of two unitary isobaric data, consisting of unitary classes, give
equal local supercuspidal supports of their weak base changes, when these also consist
of unitary classes. -/
theorem isobaricWeakBaseChangeLocalSupport :
    IsobaricWeakBaseChangeLocalSupportStatement.{uK, uV, uF, uE, uP, uQ} :=
  isobaricWeakBaseChangeLocalSupport_of_pairCount isobaricWeakBaseChangeLocalSupportPairCount

end Langlands.Automorphic.Unramified
