# The stable orbit sum in geometric descent

In *A stable trace formula II. Global descent formulas*, §1, p. 14, Arthur describes the ambiguity of the unipotent factor of a stable Jordan decomposition over the places in $S$. In §2, p. 25, (2.9), the inner sum uses the orbit under the **global** stable component group. This module constructs the part of that sum attached to one fixed global representative, including its component denominator.

Fix the local descendant `d` and a distribution basis `D` satisfying `StableCompatible`. Assume that the projection from the pairs of components and automorphisms to local components is surjective. The range of their induced action on a unipotent label $b$ is `localOrbit`. By `mem_localOrbit_iff`, a label belongs to it precisely when its distribution agrees on all test functions with the pullback prescribed by a single such pair. This follows from the action formula and surjectivity.

For a rational representative $s$ whose localization is the given local point (including the component index), write $P$ for the full centralizer of $s$ modulo its identity component. Restrict the action along the diagonal on $P(F)$ to obtain `globalAction`. Its orbit `globalOrbit` is finite and contained in `localOrbit`. For a quasi-split descendant $H$ with coefficient families `C`, `normalizedOrbit` is

$$
\frac{1}{|P(F)|}\sum_{a\in P(F)\,b} b^H_{\mathrm{ell}}(a).
$$

The finite set is the range of the orbit map, so each distinct index in `D.Δunip` occurs once. `normalizedOrbit_eq` follows by equality of orbits when one label belongs to the other's global orbit. This argument gives no invariance under moving between distinct global orbits in the same local orbit. If the full global centralizer is connected, $P(F)$ is trivial, the orbit is a singleton and `normalizedOrbit_of_connected` gives `C.bEll hH b.val`.
