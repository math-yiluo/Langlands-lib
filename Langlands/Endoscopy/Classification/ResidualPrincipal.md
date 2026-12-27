# Principal factors under parabolic induction

`Transfers.PrincipalFactors` specializes `ECR.Parabolic.Factors` to the principal data of one `PacketTable`. The first key is the larger one. The two ordered choices must agree on both twisting characters, satisfy the positive index condition and have the same negative key. The hypotheses include the first endoscopic character relation at the three distinct positions and a finite expansion of the positive constant term on connected tests.

`stableAt` transports the table's principal matching to the parameter presented by a side. `rechart` handles the universe convention of `Factors`, which places the principal coset in the universe of the ordered embeddings. This requires the cosets to be small in that universe, automatic when the two universes coincide. Pullback by a type equivalence preserves the test predicate, extended character and matching. Only the principal embedding is used, so the new embedding type is a singleton indexing this same embedding. `rechart_test` constructs the corresponding test for each given match.

The unchanged negative side uses `Side.fromKey` to undo the identification of the connected test space with the one at its key. The two principal tests in `Side.common_match` are the same test transported by the equality of keys, so their extended traces agree. This requires a principal preimage of the given negative test.

On the positive side, write $u_j$ and $v_j$ for the GL and residual tests in the supplied expansion and $d$ for the sheet count. The positive test in `send` is

$$ d^{-1}\sum_j \Theta_{\mathrm{GL},\eta}(u_j) v_j . $$

Here $\eta$ is the positive twisting character on the larger side. The sum belongs to the Schwartz–Bruhat space and vanishes off the identity component term by term. `send_pos` verifies the pointwise average used in `Factors.Linked`.

`PositiveTrace` asks for principal matches at the actual keys of the positive factors and the twisted induction identity for those matches, with the same weights and sheet count. `linked` transports these matches, applies `common_match` and uses `send_pos` to prove the link for a pair of connected tests. This construction assumes `PositiveTrace` and the indicated negative preimage. It does not establish twisted induction, surjectivity of principal transfer or compatibility of the resulting pair with ambient matching.
