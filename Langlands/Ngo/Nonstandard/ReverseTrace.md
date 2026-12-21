# Local comparisons and trace functions on the anisotropic locus

This module implements the trace implication in Ngô, *Le lemme fondamental pour les algèbres de Lie*, §8.8.8, under explicit geometric hypotheses. It follows the reversal in §8.7. One need not choose a common transverse open for the two complexes in this direction.

## Products over extensions

A `FiberAction` is a commutative group scheme acting on a scheme over a field $K$, with finiteness and separation as needed for the stable trace formula. For two such actions, `ExtensionProduct` in degree $d$ gives an extension $E/K$ of that degree and a pair of [product presentations](ReverseProduct.md) over $E$ with isogenous neutral quotients. The presentations use paired local data over a common finite set of places. Each global action in the presentations is identified with the scalar extension of its original action by group and space isomorphisms compatible on every test scheme (`FiberAction.Realizes`).

`ExtensionProduct.Matches` means that the Lie integral identities hold for the local pairs, with all matching Haar measures. For $K$ finite, `ExtensionProduct.powerTrace_eq` first uses [compatibility with scalar extension](StablePowers.md) to convert the stable traces of the $d$-th powers into stable traces over $E$. The product comparison applies the local identities to these latter actions. The decomposition may vary with the extension.

## Returning to the base

Let $X$ be separated of finite type over a finite field $k$, and let $C,F$ be bounded constructible complexes with invertible coefficient prime. At each finite point $x$ of $X$, `LocalComparisonAt` asks for two [stable fiber identifications](StableFiber.md) over $K=\kappa(x)$, and products as above with matched local identities in every positive degree over $K$.

`LocalComparisonAt.powerTrace_eq` transports the power comparisons to the local geometric Frobenius operators at $x$. A rational point over the extension of $k$ of degree $d>0$ lies above some such $x$. Its trace is computed by the power $d/[\kappa(x):k]$ of local Frobenius. Consequently `arithmeticTrace_eq_of_local_matches` gives equality of trace functions over every finite extension. The calculation addresses the trace equality in §8.8.8. It leaves the geometric realizations, local inputs and passage from trace functions to perverse semisimplifications separate.
