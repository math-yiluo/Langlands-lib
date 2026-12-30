# Integrating on the fibres of the individual place heights

This auxiliary construction supplies the product measures used for level
characters in `FibreCoefficients`, in the setting of Arthur, *A stable
trace formula I*, §3, pp. 38–39 and §6, pp. 88–89, especially (6.6).

For a level \(L\), `contribution L v` is the height of a tuple supported
at \(v\). It uses the rational characters over the global field. Write
\(H_v\) for its kernel. On the level domain, `joint` records all these
heights separately and `subgroup` is its kernel \(N\). Single-place
insertions of \(H_v\) have trivial total height. The product subgroup
criterion then puts every tuple in \(\prod_v H_v\) in the level domain,
even when that domain allows nonzero heights coming from the central
datum. Restriction of the tuple coordinates gives a topological group
isomorphism `coordinates` from the product onto \(N\). Continuity of
height and evaluation gives closedness of both kinds of kernels.

For a connected reductive group with a level measure \(dg\), take any
Haar measures \(dy_v\) on the local kernels. With the Borel structure on
\(X=N\backslash L.\mathrm{Domain}\), `exists_fibres` constructs a
measurable representative map \(s\) and a sigma-finite measure \(d\nu\)
such that \(N s(x)^{-1}=x\) and
\[
 (x,y)\longmapsto s(x)\,\mathrm{coordinates}(y)
 \quad\text{pushes } d\nu\,\prod_v dy_v \text{ to } dg.
\]
The proof transports the product Haar measure to the closed normal
subgroup. `KernelRank.inversion` supplies right invariance on the level
domain. `MeasuredSection.exists_of_normal` then gives the representatives
and the quotient measure. Composition with the product coordinate change
gives the stated measure identity. This construction concerns integration
and leaves the character factorization and transfer identities open.
