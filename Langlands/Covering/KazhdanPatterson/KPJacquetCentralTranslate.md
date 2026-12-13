# Recovering a character value from central translates

`hasCharacterValue_of_central_tail` is a finite-dimensional argument for an admissible finite-length smooth representation. If the character values at $z^j g$ for a central $z$ equal $c^j b$ for all large natural $j$, with $c$ a complex unit, the character value at $g$ is $b$.

For each Haar measure, write the distribution as a sum of irreducible distributions by additivity on composition factors. Form the subspace of tuples of coefficients for which the corresponding linear combination of distributions agrees near $g$ with the last coefficient times Haar measure. Intersecting neighborhoods gives closure under addition. Schur's lemma supplies the central eigenvalues on the irreducible factors. Left translation and Haar invariance put all sufficiently late iterates of the tuple $(1,\ldots,1,b)$ in this subspace under the diagonal map with these eigenvalues and final entry $c$.

The auxiliary lemma `removeTranslate` takes the subspace whose full forward orbit stays in the given subspace. The diagonal map restricts to an injective endomorphism there, hence a surjection by finite dimensionality. One can thus go backwards to the original tuple. This gives a local distribution identity without requiring individual character values for the factors.
