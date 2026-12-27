# Comparison characters for finite products of real elliptic transfers

Consider a finite family of real nonsplit quadratic tori. At each coordinate take the real Whittaker scalar `realLambda` for the chosen additive character parameter, a pinning parameter, and a family of regular orbit measures. Choose smooth auxiliary characters $\rho_i$. Assume `IsChi` for each $\chi_i$ and the identity $\mathrm{rootParameter}(\chi_i,x)\theta_i(\mathrm{hilbertMap}(x))=1$ for all quadratic units. The auxiliary sums also take the local $a$-data parameters $s_i$ in the convention of `auxiliaryOrbitSum`.

`Pairs` is the product of the fibre products of the auxiliary groups and root covers. `roots` and `units` extract its two tuples of arguments. Define the character

$$M(y)=\prod_i\mathrm{auxiliaryMu}(\rho_i,y_i)$$

using the real local classes at each coordinate. The equivalence `compare` transports genuine test tuples to auxiliary ones. `read_compare` proves that this transport multiplies pure tensor evaluation by $M(y)$, by applying `realTestComparison_apply` at every coordinate. `auxiliary_eq` gives the same rule for the product of regular orbital sums, by `auxiliaryOrbitSum_eq`.

## Finite interpolation in both directions

Choose a tuple $\sigma(r)$ of pairs for each sample $r$ in a set of regular tuples and a tuple $b_j$ of pairs for each term of a finite target distribution. For a fixed source functional $B$ on tuples of group tests, `comparison_iff` identifies the following two interpolation conditions.

* On auxiliary tests, pair $B$ with the sum of evaluations at the auxiliary arguments of $b_j$ with coefficients $c_j$.
* On genuine tests, pair the same $B$ with evaluations at the root arguments of $b_j$ with coefficients $c_j M(b_j)$.

Both conditions use the respective products of orbital sums and test evaluations at the sampled arguments. Transport of tests multiplies each entire sampled row by $M(\sigma(r))$, which cancels by `interpolates_mul_units_iff`. The endpoint weights remain inside the sum. `comparison_inverse_iff` starts with genuine coefficients and divides by $M(b_j)$ to obtain the auxiliary coefficients.

This argument is algebraic. It assumes the two arguments in each local pair lie over a common torus point, as encoded by the fibre product. It does not require their common projection to equal a prescribed parameter, Haar compatibility of the regular measures, or a product formula asserting that $M$ is trivial at the chosen arguments.
