# Isolating cuspidal terms of a signed comparison

This is an internal reduction of the spherical part of the fixed-norm comparison. It separates individual parameter systems before constructing two Hecke expansions. The analytic input, including convergence, remains a hypothesis.

## Data and hypotheses

`KPSphericalCuspidalFamily.cusp` forgets the attached system and takes the underlying positive-rank cuspidal class. Write $p_i$ for the given family member's parameters outside $V$. For a fixed test, `SignedComparison` uses three types of terms.

* A covering term $x$ has coefficient $b(x)$. Nonzero terms satisfy $Q(x)$. The prescribed fibre $L(i,x)$ is exactly the conjunction of $Q(x)$ and equality of the term's parameters with $p_i$.
* A linear cuspidal class $A$ has signed coefficient $-a(A)$. Nonzero terms have the isobaric parameters of the singleton $[A]$. Every designated class $A=\operatorname{cusp}(i)$ is assigned $p_i$, even if its coefficient is zero.
* Each remaining term $j$ has a signed coefficient $d(j)$. A nonzero term has the parameters of a product of $k\ne1$ cuspidal blocks. There is no need to aggregate different occurrences of such a product.

The map $u$ assigns parameters to all three types of terms, and $z$ embeds parameter systems into scalar coordinates. `BoundedWordMoments` for the composite and the signed coefficients requires boundedness per coordinate, closure under conjugation and unconditional zero sums for all words. One possible embedding is `heckeLetters`, the standard Hecke scalars and their complex conjugates. Injectivity follows place by place from `eq_of_standardHeckeScalar_eq`. The lemma `heckeLetters_bounded` needs only bounds on the unconjugated scalars in addition to the word identities.

## Proof

`SignedComparison.fibre` proves that the sum of $b$ over $L(i,-)$ is $a(\operatorname{cusp}(i))$. Apply `BoundedWordMoments.fibre` to the coordinate value of this linear class. Injectivity gives equality of parameter systems. Among the terms of nonzero weight, `KPHasIsobaricParameters.unique` forces any linear class in that fibre to be the designated class and `KPIsobaricBlockProduct.separate_singleton` excludes all remaining terms. The auxiliary `extract_left` splits the sum of the indicator into the covering sum and the single negative coefficient. Its equality also holds for vanishing coefficients.

`SignedComparison.expansion` restricts $b$ to the union of the prescribed fibres. Summability follows from the empty word by restriction. The formula for $L$ gives `CompatibleFibres`. Apply `exists_satakeExpansion` to obtain both spherical sums. The covering weights agree with $b$ on every prescribed fibre, so uniqueness of sums identifies the linear weights there with $a$. The result holds simultaneously for the entire family, including multiple presentations of a class.

## Separate sums for a given test

`TraceParameters` collects the term identifications above. With those identifications, `WordTraceComparison` asks for a bound for each standard scalar and three convergent sums for every word in these scalars and their conjugates. If the discrete covering sum equals $s$ and the linear cuspidal sum equals $t$, the remaining signed terms must have sum $t-s$. This sign convention puts the covering correction on the positive side and the linear correction on the negative side. `WordTraceComparison.signed` negates the linear cuspidal sum and combines the three sums over the disjoint union. The result is a `SignedComparison` since $s+(-t+(t-s))=0$.
