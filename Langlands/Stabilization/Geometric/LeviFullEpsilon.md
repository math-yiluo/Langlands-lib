# The three product maps in measured orbital quotients

Arthur, *A stable trace formula III*, §3, pp. 39–40, (3.10)–(3.12′), extends local maps by summing over a distinguished place. This module proves existence and uniqueness of the resulting linear maps into the orbital quotients of almost compact functions for specified measured local families and finite rows. The formulas hold on the indicated spans. The geometric identification of the local maps and the choice of the indexing families are inputs to this construction.

Write \(p\) for the source product with `ProductEvaluation`, \(J_i\) for the local zero spaces, \(s\) for the eligible distinguished set, \(a_v\) for the exceptional maps and \(b_i\) for the ordinary maps. Assume all infinite places are included, the central tori are identified by the Levi embedding, and eligibility holds for every component. The measured families use unitary central data.

* `epsilon` has source the span of products of \(J_i\) and target the quotient for the measured orbital integrals. Its local support hypotheses are `Compact` for the ordinary classes and `Projected` for the exceptional classes.
* `auxiliary` has the same source and uses the quotient by finite rows of orbital integrals. The local conditions `rowCompact` and `rowProjected` ask for a preimage with the corresponding height bound under the surjection from ordinary orbital classes. The two lifting lemmas recover actual representatives by the compactness criterion and the projected height construction. No linear choice of these preimages is required as input.
* `principal` has source the intersection of this span with the kernel of the global map \(q\) acting on products by the tensor of the local \(\sigma_i\). Here \(a_v\) is defined on \(J_v\cap\ker\sigma_v\). The ordinary maps must vanish on \(\ker\sigma_i\) in the local row quotients. The proof uses `LeviEpsilon.unstable`, which uses the spanning theorem for the unstable intersection.

For maps \(N_i\) from the local quotients to distribution coordinates, the evaluation in each case is the epsilon transformation for \(N_v a_v\) and \(N_i b_i\). In particular `ProductEvaluation.epsilon_product` gives on pure tensors the sum

\[
 \sum_{v\in s} N_v(a_v(f_v))(\gamma_v)
     \prod_{i\ne v} N_i(b_i(f_i))(\gamma_i).
\]

In the principal case `ProductEvaluation.unstableEpsilon_product` keeps only places where the exceptional map is defined. On a generator having an unstable factor, an omitted term already has a zero ordinary factor elsewhere.

The proofs take the linear representatives given by the local lifting results and pass to `fullClass` or `rowClass`. The computation of the regular values of these classes identifies them with the product transformation. The distribution evaluation follows on the same representatives. Injectivity of regular values on the respective quotients gives uniqueness, independently of the representatives used. The results do not identify arbitrary finite rows with stable orbital integrals or establish the local support bounds for a given weighted difference.
