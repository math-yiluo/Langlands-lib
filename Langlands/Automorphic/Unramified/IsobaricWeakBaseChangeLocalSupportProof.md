# Proof of the local support comparison under isobaric weak base change

The theorem `isobaricWeakBaseChangeLocalSupport` proves
`IsobaricWeakBaseChangeLocalSupportStatement` at all six universe
parameters. Let `E/F` be a cyclic extension of number fields with compact
adèle quotients. Let `A`, `B` be unitary isobaric data over `F` with unitary
weak base changes `C`, `D` over `E`, and `v` a finite place of `F` with a
unique place `w` above it. Let `sA`, `sB`, `sC`, `sD` be local supercuspidal
supports of `A`, `B` at `v` and of `C`, `D` at `w`, all consisting of unitary
classes. If `sA = sB`, then `sC = sD`.

`isobaricWeakBaseChangeLocalSupport_of_pairCount` derives the comparison
from `IsobaricWeakBaseChangeLocalSupportPairCountStatement`. The main theorem
applies it to `isobaricWeakBaseChangeLocalSupportPairCount` (module
`IsobaricWeakBaseChangeLocalSupportPairCountProof`).

## Proof

Choose a Hecke character `κ` of `F` whose kernel is the norm group of `E`
(`HeckeCharacter.cyclicNormKernelCharacter`). Apply the pair count to the
pairs `(A, A; C, C)`, `(A, B; C, D)` and `(B, B; D, D)`. When `sA = sB`, the
three left-hand sides, which depend only on the supports over `F`, are
equal. So the three right-hand sides are equal:
`⟨sC, sC⟩ = ⟨sC, sD⟩ = ⟨sD, sD⟩` for the counting form
`⟨s, t⟩ = #{(x, y) ∈ s × t : x = y}` (`countLocalConstituentPairs`). Then
`⟨sC − sD, sC − sD⟩ = 0`, that is, the sum of the squared differences of the
multiplicities vanishes. `eq_of_countLocalConstituentPairs` (module
`LocalConstituentPairCount`) concludes `sC = sD`.
