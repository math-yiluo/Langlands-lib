# Independence of the inclusion and quotient in the mixed comparison

AGIKMS, Proposition 4.5.2, printed pp. 94–95, compares the actions on the submodule and quotient of a nonsplit extension. The maps obtained by taking the terminal quotient of the cut complex may differ from those used for normalized intertwining operators. The following argument permits both choices of maps once the three representations have been identified.

Let $e$ be a nonsplit sequence $0\to U\xrightarrow{j}V\xrightarrow{q}W\to0$. Assume the ends are irreducible and have only scalar endomorphisms. For a surjective intertwiner $p:V\to W$, the composite $pj$ must vanish. Otherwise it would be an isomorphism, and $(pj)^{-1}p$ would retract $j$. Hence $p$ factors through $q$. In `quotient_scalar` a linear section of $q$ constructs the factor, which is equivariant by vanishing on the kernel. The factor is scalar, and its scalar is nonzero by surjectivity of $p$ and nontriviality of $W$.

Now suppose $0\to U\xrightarrow{i}V\xrightarrow{p}W\to0$ is also exact. Then $j$ takes values in the range of $i$. In `inclusion_scalar` the inverse of $i$ on its image gives an equivariant endomorphism of $U$ by composition with $j$. Thus $j=ci$ for some scalar $c$.

`Extension.signedOfMaps` takes a twisted linear operator $T$ on $V$ with $Ti=r iS$ and $pT=\beta A p$. Substitution of $j=ci$ and cancellation of the nonzero scalar in $p=bq$ give $Tj=rjS$ and $qT=\beta A q$. This realizes `MixedOperators.Signed` for the specified sequence $e$ and the same operator $T$. No condition on the endomorphism ring of $V$ is needed.
