# Normalizing the Cartan involution on a lowest weight line

These derived lemmas supply the finite-dimensional factor in the lowest
compact type calculation for Knapp, *Representation Theory of Semisimple
Groups* (1986), Theorem 12.26, printed pp. 460–462 and (12.62) on p. 464.

`exists_cartanInvolutionOn_of_lowestWeight` starts from an irreducible Lie
algebra representation with a nonzero lowest vector $f$ for a compact
Cartan and a positive system defined by $X_0$. Twisting by the Cartan
involution preserves irreducibility since the involution is surjective.
The sorted root basis has increasing grades $-\operatorname{Im}\alpha(X_0)$
for $H=iX_0$. These grades are the adjoint eigenvalues because the roots
are imaginary on the compact Cartan. The Cartan involution fixes the Cartan
pointwise and preserves each root space. Thus in both representations all
basis elements of nonnegative grade act on $f$ by matching scalars. At
positive grade they annihilate it, and at zero grade they act by the Cartan
weight, since regularity of $X_0$ excludes nonzero roots of grade zero.

`exists_intertwiner_of_matching_highest_vectors` now gives an intertwiner
$J$ fixing $f$. The kernel of $J^2-1$ is stable and contains $f$, so
irreducibility makes $J$ an involution. `lowestWeightCartanInvolution`
selects this operator. It is uniquely determined by the intertwining law
and the normalization on $f$. Indeed, the kernel of the difference of two
such operators is stable and contains $f$, so it is the entire module.

For an irreducible finite-dimensional Hilbert representation of a connected
group, `finiteDimensional_isIrreducibleLieRepresentation` uses a nonzero
vector in the Harish-Chandra space to ensure nontriviality. Every nonzero
stable subspace contains the cyclic module of any of its nonzero vectors,
which is the entire space by `finiteDimensionalCyclicLieSubmodule_eq_top`.

Finally `hasLowestCompactCartanHighestWeight_of_finite_translation` uses
cyclicity of a lowest vector of weight $-\mu$ to obtain the bottom line and
positive-root weight bound from `CyclicCompactCartanWeights`. The normalized
involution has eigenvalue one there. Applying `CompactCartanGeneralTranslation`
gives lowest compact highest weight $\lambda+\rho-2\rho_K$ after translation
under the same parameter and admissible seed assumptions, with only
irreducibility, finite dimensionality, the Harish-Chandra realization and the
specified lowest vector required of the finite factor.
