# Extension stability of arithmetic weights

Fix a separated scheme $X$ of finite type over a finite field $k$ and a
prime $\ell$ invertible in $k$. `ArithmeticExtensionsStatement` asserts
that the functor `weilRealization k ℓ X` from bounded constructible
arithmetic complexes to Weil complexes admits a coherent comparison with
shifts making it triangulated.

Fix an embedding $\iota:\overline{\mathbf Q}_\ell\hookrightarrow\mathbf C$
and a real number $w$. The same statement asserts `ExtensionStable` for
each of the three properties

* upper weight bound $w$ on the Weil realization,
* lower weight bound $w$, defined by upper bound $-w$ on its Verdier dual,
* purity of weight $w$, the conjunction of these bounds.

Here `ExtensionStable` means that the property contains zero, is invariant
under isomorphism and holds for $B$ in a distinguished triangle
$A\to B\to C\to A[1]$ whenever it holds for $A$ and $C$.

The upper bound under extensions is the step in Beilinson, Bernstein
and Deligne, *Faisceaux pervers*, Astérisque 100 (1982), proof of
Theorem 5.4.1, p. 141, used to reconstruct a weight bound from the
perverse cohomology objects. The lower bound follows by duality.
The assertion about realization supplies the passage from the exact
geometric fibre descent functor on sheaves to these triangle arguments
in the arithmetic category.
