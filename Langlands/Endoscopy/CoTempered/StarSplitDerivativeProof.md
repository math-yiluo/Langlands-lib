# Proof by equality in the packet bound

`starSplitDerivative` proves `StarSplitDerivativeStatement` with its universe parameters `u i j v w o r` and all of its hypotheses. Put $N=k!$ and, for a source occurrence $a$ and a target label $q$, let
$$
n_a(q)=\bigl(F^k e_{s(L.\mathrm{label}(a))}\bigr)(t(q))\in\mathbb N
$$
be the undivided multiplicity, so that $D(L.\mathrm{label}(a))(q)=n_a(q)/N$ by `coeff_apply`.

## Signs at a target label

Fix a target occurrence $j$ and an occurrence vector $x$ with exactly one nonzero entry among the selected occurrences, and let $y$ be the class that the hypothesis supplies. Evaluate the comparison at the label $M.\mathrm{label}(j)$. Multiplicity freeness of $M$ (`packetVector_label`) reduces the right side to the single value $c=M.\mathrm{pairing}(j)(y)$. Write $a_i$ for the source values $L.\mathrm{pairing}(i)$ at the class of $x$ and $n_i=n_i(M.\mathrm{label}(j))$. Then $\sum_i a_i n_i/N=c$, where every $a_i$ and $c$ is $\pm1$ by `GoodFamily.addChar_sign`. Multiplying by $cN$ and separating the indices with $a_i=c$ from the others gives
$$
\sum_i n_i=N+2\sum_{i\,\colon\,a_i\ne c}n_i .
$$
The private lemma `starSigns` verifies this identity after casting into $\mathbb C$, checking the four choices of the signs $a_i$ and $c$. The packet bound at the ambient label $t(M.\mathrm{label}(j))$ says $\sum_i n_i\le N$. Hence the last sum vanishes, $\sum_i n_i=N$, and $a_i=c$ whenever $n_i\ne0$.

## The scalar

For a selected occurrence $m$, the basis vector $e_m$ has exactly one nonzero selected entry (`starSingleSplit`). Testing with it shows that the undivided multiplicities at every target label add up to $N$, so the divided coefficients there add up to one. At the target occurrence given by the hypothesis `M.Occ`, the stable equality therefore reads $1=\varepsilon\cdot M.\mathrm{pairing}(j)(0)=\varepsilon$, so $\varepsilon=1$.

## Separation of characters

By the sign step, two source occurrences contributing to the same target label have equal character values at the class of every tested vector. The private lemma `starSeparate` deduces that the two characters are equal. Each selected generator $e_m$ is itself a test. For an unselected occurrence $l$, fix a selected $m$. The vector $e_m+e_l$ has exactly one nonzero selected entry. Its character value is the product of the values at the two generators. The values at $e_m$ already agree and are nonzero, so they cancel. Thus the characters agree on every generator, and `GoodFamily.addChar_ext` gives their equality. Injectivity of the source pairing then makes the two occurrences equal.

## Conclusion

At a label $q$ outside the target labels, the stable equality makes $\sum_a D(L.\mathrm{label}(a))(q)$ zero. The multiplicities are natural numbers, so each term vanishes. At a target label at most one source occurrence contributes, by separation. Its multiplicity is then the whole total $N$, so its divided coefficient is one. This gives the three fields of `StableDerivative` with scalar one:

- every divided coefficient is $0$ or $1$ (`effective`);
- the total is the unweighted target packet vector, whose entries are $1$ at target labels and $0$ elsewhere (`simple`);
- the stable equality with $\varepsilon=1$ is the hypothesis itself (`stable`).

The main theorem raises the heartbeat limit to the finite value 800000.
