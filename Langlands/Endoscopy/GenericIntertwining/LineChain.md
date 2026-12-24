# Assembling maximal steps on a line

This module derives a compatibility criterion for the nonarchimedean maximal reduction in AGIKMS v3, §§2.1–2.3. `CompactModel.IntegralFamily.ChainAt` records an open starting region and a regular chain for the actual operator throughout some punctured neighborhood of a point \(q\). The starting region concerns the original integrals. The point \(q\) concerns the local coefficient comparison and may lie outside that region.

`TorusLine.continuous` proves continuity in the compact-open topology on unramified characters. On the discrete valuation image the topology is tested by evaluation, where the line is given by a complex exponential. Multiplying by the initial character after applying the continuous identification with the unramified character group gives the result.

`ContinuedStep.first_chain` starts with a maximal move, a simultaneous regular point and the corresponding maximal input near \(q\). `ContinuedStep.chain_snoc` appends a maximal move using the block pairings and the maximal input for the new second operator near \(q\). These steps use compact representatives and constant underlying linear identifications along the corresponding lines.

For the extension, one point in both the preceding starting region and the new initial region suffices. Continuity gives an accumulating overlap there. `IntegralFamily.eq_of_overlap` identifies the preceding operator with the new first factor at all common regular values. The joint initial point also gives a simultaneous regular point of the new triple, so that all three operators are defined sufficiently near \(q\) off \(q\). Intersecting these conditions with the preceding chain and the new maximal input permits `RegularChain.snoc` to use exactly the required operator. Each extension compares only adjacent families.

`IntegralFamily.ChainAt.regularValues` uses agreement of the specified unnormalized family with the resulting regular operator to obtain `RegularValues` for the Shahidi coefficients. The construction assumes the given maximal inputs, geometric data, character identifications and adjacent overlaps. The scalar comparison and normalized specialization are separate.
