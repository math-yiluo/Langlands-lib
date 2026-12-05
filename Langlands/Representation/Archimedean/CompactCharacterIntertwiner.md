# Intertwiners from compact character integrals

Let \(K\) be a compact topological group with a finite left-invariant Borel
measure \(\nu\). Let \(E\) be a complex Banach space with a jointly continuous
action \(\sigma\), and let \(W\) be a complex representation \(\tau\) with
continuous matrix coefficients. For \(x\in E\) and a linear form \(\ell\) on
\(W\), `compactCharacterIntertwiner` defines the linear map
\[
w \longmapsto \int_K \ell(\tau(k^{-1})w)\,\sigma(k)x\,d\nu(k).
\]
This is the rank-one instance of the compact averaging argument for
intertwiners. The integrands are continuous on a compact space.
`compactCharacterIntertwiner_apply_action` uses the substitution \(k=ac\)
to show that the evaluation on \(\tau(a)w\) equals the action of \(\sigma(a)\)
on the averaged value at \(w\).

For a finite basis of \(W\), `sum_compactCharacterIntertwiner` sums the
averages for the coordinate forms evaluated at their corresponding basis
vectors. Linearity of integration and the diagonal formula for trace give
the integral of \(\operatorname{tr}(\tau(k^{-1}))\,\sigma(k)x\). If a
continuous linear operator \(Y\) commuting with \(\sigma(K)\) is nonzero
on this integral, at least one summand has nonzero image under \(Y\).
`exists_intertwiner_of_compactCharacterIntegral` composes that summand's
intertwiner with \(Y\) to obtain a nonzero intertwiner whose image lies in
the range of \(Y\).
