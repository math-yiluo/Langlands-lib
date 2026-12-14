# Local occurrence in exchange coordinates

Let $e:H\simeq G^2$ be a topological group isomorphism taking $\theta$ to
the swap. The representation `exchangeRep e ρ` is the pullback of the
external square of $\rho$ along $e$. Its exchange operator is the linear
equivalence given by reindexing the two tensor factors. The lemma
`exchangeRep_intertwine` proves $S\rho_{\rm ex}(x)=\rho_{\rm ex}(\theta x)S$
by reducing to pure tensors with scalar coefficients. Admissibility and
irreducibility for irreducible admissible $\rho$ follow from the corresponding
finite tensor product results, using `admissibleSchur_scalarEndomorphism`
for the scalar endomorphism hypothesis and transporting along $e$.

## Occurrence

Write $i:H\to A$ for a homomorphism, $\pi$ for a norm-preserving action of
$A$ by bounded linear maps on a complex Hilbert space, and $j$ for
`exchangeFirst e`, the first coordinate inclusion. Suppose $G$ is second
countable, locally compact, Hausdorff and totally disconnected with Borel
Haar measure, and the action via $ij$ is strongly continuous. Assume an
irreducible admissible $\rho$ occurs via $ij$ and its occurrences there
separate bounded operators. Suppose a surjective bounded linear map $T$
satisfies $T\pi(i(x))=\pi(i(\theta x))T$.

`exists_exchangeOccurrence` produces a nonzero equivariant map for
`exchangeRep e ρ` via $i$. Indeed, if two bounded operators agree on all
occurrences via $i\theta j$, composing both on the right with $T$ gives
operators agreeing on all occurrences via $ij$. Separation and surjectivity
then imply equality. The images of $j$ and $\theta j$ commute and
$j(e(x)_0)\theta(j(e(x)_1))=x$, as checked coordinate by coordinate. Thus
`exists_splitOccurrence` applies and gives the required map.

## Origin

This is a specialization of the commuting actions construction in
`HarrisClozelSplitOccurrence` to the exchange of two places above a split
place. The permutation convention agrees with the twisted distribution in
`HarrisClozelDivisionSelectionTests`. The argument needs an occurrence and
separation at just the first place.
