# Abelian Cartans in the compact Lie algebra

`RealReductiveGroup.exists_compact_cartan` extends any commuting set in the real compact algebra to an abelian Cartan subalgebra there. This internal construction is useful for fitting prescribed compact directions into the Cartans of a compact transfer.

Zorn's lemma enlarges the set to a maximal commuting set. Its Lie span is abelian. If $X$ normalizes that span and $Y$ belongs to the set, then $[Y,[X,Y]]=0$. Trace invariance gives zero trace pairing of $[X,Y]$ with itself. The adjoint acts by negation on compact elements, so positivity forces $[X,Y]=0$. Thus $X$ belongs to the maximal set and the span is self-normalizing.

For a real abelian compact subalgebra $T$, `compactRealImage` takes its underlying real subspace inside the full Lie algebra. `compactComplexification` pulls the complex span of that subspace back to the complexified compact algebra. The bracket on pure tensors gives abelianness. The image in the full complex algebra is the entire complex span, as each real generator already lies in the compact algebra. The adjoint preserves this space by conjugating the scalars and negating the real generators.

If $T$ is a Cartan, `compactComplexification_isCartan` proves that the complexified subalgebra is a Cartan as well. Any real coefficient of an element of the complex span belongs to the original real subspace. Taking such a coefficient commutes with bracketing on the right by a real generator. Hence a complex normalizer element has real and imaginary parts in the real normalizer, which is $T$. Recombining these two parts proves self-normalization.
