# Integration of weighted fibre sums

`restrictedFiberSum p S F y` sums \(F(x)\) over the points \(x\in S\) with \(p(x)=y\). It uses the unconditional sum in the codomain of \(F\). `restrictedFiberSum_eq_sum` reindexes a finite fibre using any finite type equivalent to it.

Let \(p:X\to Y\) be measurable, with \(X\) second countable and its open sets measurable. Suppose each point of the measurable set \(S\) has an open neighbourhood \(U\) such that \(p|_U\) is a measurable embedding and \(p_*(\mu|_U)=\nu|_{p(U)}\). If \(F\) is measurable and integrable on \(S\) for \(\mu\), `integrable_restrictedFiberSum_of_locally` proves that its fibre sum is integrable for \(\nu\), with
\[
 \int_Y\sum_{\substack{x\in S\\p(x)=y}}F(x)\,d\nu(y)
   =\int_S F(x)\,d\mu(x).
\]
The codomain of \(F\) is a second-countable real Banach space with its Borel structure. The sum is absolutely convergent for almost every \(y\) even if some fibres are infinite.

The proof takes a countable subcover of the union of the neighbourhoods and disjointifies it on \(S\). Each branch sends its restriction of \(F\) to a measurable function on the branch image, extended by zero to \(Y\). The image of each piece inherits the corresponding pushforward identity by injectivity on its neighbourhood. For a fixed \(y\), the branches with \(y\) in their images index the fibre in \(S\). Summing the integrals of the extended norms gives \(\int_S\|F\|\,d\mu\). This bound ensures integrability of the fibre sum and justifies integrating the series termwise. The argument extends the disjoint-branch proof in `CountableBranchPushforward` from fibre cardinalities to function values.
