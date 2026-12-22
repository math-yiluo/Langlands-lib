# Integrated actions and transported packet coordinates

`transportedAction` proves `TransportedActionStatement`. The proof works with algebraic linear functionals on the representation spaces throughout: an identity between vectors is checked after applying every complex linear functional, and the algebraic dual separates vectors (`Module.forall_dual_apply_eq_zero_iff`).

## Integrals on the subgroup

For one occurrence use `Hecke.integratedAction_dual` with the full Haar measure of the row's group and the zero extension of the connected test, which is the test `TablePlace.extend` puts on the full group. The integrand vanishes off the identity component $H$. `BaseChange.integral_comap_subtypeVal` writes the integral as one over $H$ against the comap measure. Replacing the comap measure by the pushforward of the source Haar measure under the given equivalence $e$ and applying `integral_map` gives the required integral in the source coordinates. Smoothness makes the orbit map locally constant, hence every scalar matrix coefficient is continuous. Multiplication by the source test gives compact support and integrability.

## Construction

On the finite product of the occurrence spaces, form the coordinatewise representation through $e$, the paired operators scaled by the inverse ambient index, and the coordinatewise integrated actions of the pulled-back tests. The first two commute by the intertwining property of the paired self-intertwiners. Expand any functional on the product as the sum of its restrictions to the individual coordinates and sum the scalar integral identities. Integrability on each coordinate justifies this finite interchange.

By `finiteRankPi` the product action has finite rank. Composing on the left with the operator still gives finite rank. For every test choose a basis of the range of this composite. A linear retraction onto the range extends the basis coordinates to the ambient space. They give both the reconstruction and the duality identities of `Simultaneous.Model`. The integral formulas for these coordinates follow by composing with the paired operator. This realizes `OnOccurrences` with the identity isomorphism on the product.

## Identification

Given a transported model, compose an arbitrary functional on one coordinate with the projection and the transport isomorphism. Its matrix coefficient identity and the subgroup integral show that the action of the source test agrees in that coordinate with the integrated action of the zero extension of the averaged test. Since the dual separates vectors, the two vectors are equal. Transport the coordinate inclusions and projections back to the model space. They resolve its identity and give the diagonal blocks of both operators required by `BlocksAt`.

For `MatchedAt` the proof supplies these blocks, the factor models `factorModel` of the positive and of the negative packet, and the two assumed identities for the map of factor tests: its value is the product of the two `connectedValue` functions, and it preserves matching.

## Dependencies

Besides the module of the statement, the proof imports only `Langlands.Endoscopy.Tempered.FactorModelProof`, for `finiteRankPi` and `factorModel`. The other results it uses are facts about finite-rank traces, Schwartz–Bruhat functions and their zero extensions, integrated actions of smooth representations, and integrals over open subgroups. It does not use the final stabilization, the local intertwining relation, the co-tempered case or the removal of the generic scalar.
