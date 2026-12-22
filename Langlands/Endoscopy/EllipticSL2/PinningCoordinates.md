# Splitting cocycles in elliptic SL₂ coordinates

Langlands and Shelstad, *On the definition of transfer factors*, §2.3, use
\(h x(\sigma_T)n(\omega_T(\sigma))\sigma(h)^{-1}\) for the splitting cocycle.
Here the ambient group is SL₂ and the chosen torus acts by multiplication
in \(F(\sqrt d)\). Write \(u=\tau(\sqrt d)\) in a separable closure \(K\),
\(g=\mathrm{eigenbasis}(u)\), \(D(v)=\operatorname{diag}(v,v^{-1})\) and
\(n(t)=\left(\begin{smallmatrix}0&t\\-1/t&0\end{smallmatrix}\right)\).

`coverMatrix` projects the derived cover of `ellipticChoice` to SL₂ on
geometric points. It is injective by simple connectedness and commutes
with Galois action by naturality. `exists_splitting_lift` takes the explicit
norm-one cocycle from `SplittingBoundary` back along `scProjectionIso`.
The pointwise inverse identities give the required equality on locally
constant cohomology. The pullback square and `splittingBoundaryCocycle_matrix`
give its matrix at every Galois element.

Two hypotheses isolate the coordinate choices in the formula.

* `IsUpperPinning` requires a conjugating torus isomorphism with conjugator
  projecting to \(g\), points of the pinned torus projecting to every
  \(D(v)\), and a Tits element projecting to \(n(t)\).
* `HasSplittingCoordinates` requires the torus part of the inversion-set
  product, in the basis \(g\), to be the identity when \(\sigma u=u\)
  and \(D(2us)\) otherwise.

`isSplittingCocycle_of_coordinates` works for any injective Galois-equivariant
matrix realization. In the first case the empty word gives the identity
Tits element. In the second, \(\sigma u=-u\) and `eigenbasis_descent` gives
\(g^{-1}\sigma(g)=n((2u)^{-1})=n(t)D(2ut)\). This supplies the torus
witness in the Tits coset. The identity \(D(2us)n(t)=D(2u)n(st)\)
then gives the cocycle formula. Applying this to the lift proves
`exists_splittingInvariant_of_coordinates`. The resulting invariant on the
preimage torus projects to the boundary of \(4dst\). This calculation is
conditional on the two coordinate hypotheses and does not construct a pinning.
