# Covered Hecke words in central cuts

Let $C$ be the trace cover of rank $r+1$ and let `hV` assert `C.IsUniformOutside V`.
Fix a continuous homomorphism $q$ from the adelic cover to a Hausdorff
topological group $G$ and a central test $t$ for a subgroup $\Gamma$ of $G$.
`IsUniformOutside.translateWord` specializes `KPTraceCentralTest.translateWord`
to the standard tests used in `AdelicUnitaryAction.uniformLetters`. Each letter
records an outside place $v$, a standard index and a Boolean selecting the test
or its adjoint. The measure is Haar measure on the twisted local extension
in the topology of the tame splitting. The uniformizer is `kpFiniteUniformizer v`.
The translating map is the twisted adelic embedding followed by $q$.
The last letter acts first. The character and central measure stay unchanged.

Assume $G$ is locally compact and second countable with its Borel measurable
space. `IsUniformOutside.insertWord` applies the same convolutions successively
to the local factors, using `traceLocalEquiv` to change coordinates. If the
full central average of $t$ has a product expression through the restricted
product map followed by $q$, `translateWord_product` gives the product expression
for the translated test. The proof uses `traceLocalEquiv_embedding` to check the
single-place maps in `HasKPTestProduct.translateWord`.

Let $dg$ be Haar measure on $G$. Suppose `π.HasCutAction q t dg T`, so that
the adelic unitary action on a complex Hilbert space factors through an action
of $G$ with continuous orbits, trivial on $\Gamma\cap Z(G)$, and $T$ integrates
$t.\mathrm{cut}$ in that action. For a word $l$, `HasCutAction.translateWord`
gives the cut action of the translated test as

$$
\left(\prod_{a\in l}^{\mathrm{ordered}}\pi.\mathrm{uniformLetters}(hV,a)\right)\circ T.
$$

Indeed the integral of one letter is the defining Hecke operator, by
factorization through $q$. `KPTraceCentralTest.translateWord_action` then gives
the formula for the entire word. Surjectivity of $q$ gives uniqueness of the
cut operator by uniqueness of the factored action. If $\Gamma$ is discrete,
$dg$ is also right invariant and the central measure is Haar, `HasCutAction.of_full_eq`
transfers a cut action between tests with the same central data and full average
by `KPTraceCentralTest.integral_cut_eq_of_full_eq`.
