# Orbital representatives and evaluations on products of distributions

In Arthur, *A stable trace formula III*, §3, pp. 39–40, the local maps take values in orbital spaces. Equations (3.11), (3.12) and (3.12′) use products of distribution arguments. The results here explain how regular orbital functions on the full product determine these other values and how local test representatives give representatives of the global function.

## Local coordinates

Use `SimultaneousTransfer.Tests` at each place, ordinary or stable according to the chosen forms. The Haar coordinate of each local space is fixed as in `Tests`. Its quotient `Q` by the common orbital kernel embeds into functions on the local index set by `regularValues`. Injectivity follows from `orbitalQuotient`. Given an injective linear realization $r$ of tests by functions, `orbitalOnFunctions` sends $r(f)$ to the regular values of the class of $f$. For a family of linear forms $L$ on `Q`, `fromRegular` sends the regular values of $x$ to $L(x)$. Both constructions use left inverses on images. Values outside the corresponding images are arbitrary.

## Global consequences

`regularOrbitalProduct` and `distributionProduct` apply these two maps placewise using `productTransform`. Their product formulas identify their restrictions to spans of products without a choice of decomposition. In particular a linear combination of products with zero regular values has zero values on all the indicated products of distributions.

Take local epsilon maps $a_v$ on the local domains and ordinary factors $b_i$, all valued in the corresponding quotients. Suppose each value admits a representative in the prescribed local function space $E_v$ or $B_i$, respectively. `ProductEvaluation.epsilon_representative` proves that the regular global epsilon function has a representative in the span of products with one factor from $E_v$ and the others from $B_i$. Every factor is also in the image of the local test realization. The proof uses `epsilon_mem` and the exact image calculation `map_singlePlaceSpan`. `epsilon_distributions` identifies the value on arbitrary products of local quotient forms with the epsilon formula defined using those forms.

`unstableEpsilon_representative` and `unstableEpsilon_distributions` give both results on the intersection with the transfer kernel. Here the exceptional maps have domain intersected with the local transfer kernels. Transfer is assumed to act on products by the tensor of local transfers, and the ordinary factors must kill those kernels.

These are algebraic results conditional on the indicated local maps and realizations. The distribution formula requires each local form to descend to the given quotient. Analytic restrictions on the representatives can be retained by the choice of $E_v$ and $B_i$.
