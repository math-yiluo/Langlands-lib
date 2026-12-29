# Proof of simultaneous matching across signed cycles

`mixedCycleTransfer` proves [`MixedCycleTransferStatement`](MixedCycleTransferStatement.md). The argument uses the individual descent theorem `cycleFactorTransfer` and the product integral formula `LeviOrbitFamily.productSum_piTensor`. It also needs linearity of the orbital sums away from pure tensors.

## Linearity

`LeviOrbitFamily.productDistribution` bundles the given product sum. The construction follows the orbital calculation in [`OrderedProductProof`](../CoTempered/OrderedProductProof.md) and uses the orbit function identities in [`CycleFactorTransferProof`](CycleFactorTransferProof.md). For a fixed tuple of points, restriction of a test along the twisted orbit is linear. On a pure tensor, `piTwistedOrbitalIntegral` gives integrability on the product quotient from integrability at each point and the comparison of centralizer measures. The space of tests with integrable restriction is closed under addition and scalar multiplication. Since pure tensors span, the restriction is integrable for every test. The integral therefore respects addition as well as scaling, and so does the finite weighted sum. This construction applies separately on the cycles and on the target with identity twists.

## A common target test

First work in product coordinates. On a pure source tensor choose one `CycleMatch` value per cycle. Apply `cycleFactorTransfer` in identity cycle coordinates to get a target factor test with the chosen value and with all factor orbital identities. The tensor of these tests works for every tuple of orbital indices by the product formula on each side. The character hypotheses give equality of the two character values by multiplying the same chosen numbers.

The lemma `matchSpan` extends this simultaneous existence statement by induction on span membership. Zero has witness zero, sums have the sum of the witnesses, and scaling uses the same scalar on the witness. This does not require a canonical choice or a uniqueness assertion for single transfers. Finally, use the inverse pullback to move the original source test to product coordinates and pull the witness back to the original target. Composing the product distributions with the inverse pullbacks gives exactly the stated values on arbitrary tests.
