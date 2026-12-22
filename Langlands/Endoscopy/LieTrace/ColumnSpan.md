# The simultaneous image of Fourier orbital evaluations

Let $V$ be a locally compact Hausdorff totally disconnected space with an additive group structure. Let $\mu$ be a Borel measure finite on compact sets and positive on nonempty opens. Write $S$ for the complex locally constant compactly supported functions. Consider a surjective complex linear endomorphism $T$ of $S$ and a family $Q_i$ of complex linear forms on $S$, with arbitrary index set $I$.

`ColumnSpanStatement` uses three conditions.

* `CommonPeriods` requires that for every compact $K\subseteq V$ there be an open additive subgroup $L$ such that $Tf$ is invariant under all translations by $L$ whenever $f$ vanishes outside $K$.
* `HoweFinite` requires that for each open additive subgroup $L$, the restrictions of the $Q_i$ to $L$-invariant tests span a finite-dimensional space.
* `KernelExpansion` gives a conull set $R$ and a family of densities $k(z)_i$. For each $i$ and each $z\in R$ the density is constant on some neighborhood of $z$, which may depend on $i$. For every $f\in S$ and $i\in I$ the product in the following integral is integrable and
  $$Q_i(Tf)=\int_V f(z)k(z)_i\,d\mu(z).$$

The conclusion is the equality of subspaces of $\mathbb C^I$
$$
 \{(Q_i(f))_{i\in I}: f\in S\}
 =\operatorname{span}_{\mathbb C}\{k(z): z\in R\}.
$$
Thus each column is attained by a single test simultaneously for the entire index set, and only finite linear combinations are needed in the other direction. There is no topology on the space of rows in this assertion.

## Relation to Lie algebra transfer

This is a derived image criterion motivated by J.-L. Waldspurger, *Une formule des traces locale pour les algèbres de Lie p-adiques* (`waldspurger-1995-formule-des-traces-locale-lie`, SHA-256 `f4603dfb45b6415e23f06e48c0931c4712b01f1737e172c31c45ea5f8ba84e50`), IV.1, p. 54, IV.7, p. 59, VI.4, p. 73 and VIII.7, Remark (8), pp. 91–92. The last argument expresses Shalika germs using finitely many regular kernel columns and uses the pointwise comparison to pass to stable germs. The criterion here uses finite rank on an entire family of rows in place of the germ expansion. For a fixed compact bound on the support of $f$, common periods and finite restriction put $(Q_i(Tf))_i$ in a finite-dimensional space. There, linear forms can be tested on finitely many coordinates. This explains why the separate local constancy and integral hypotheses suffice.

In the orbital application $T$ is Fourier transform, $R$ the regular semisimple locus, and the rows come from classes with representatives in a common compact set. IV.1 treats compact open periods. For Hausdorff topological additive groups a noncompact open subgroup has no nonzero invariant test, since it is closed and a nonzero value forces an entire coset into a compact support. The density in the criterion includes all measure and discriminant factors for integration on the ambient vector space. Applying the criterion to particular orbital sums requires those density identities, finiteness on the chosen classes and control of the cutoffs extending a bounded comparison to all classes. This module states the criterion and does not assert those inputs.
