# Proof of the reconstruction by packing

`initialPacking` proves `InitialPackingStatement`. The proof uses the negative word argument of `ECR.NegativePacking` to carry out the reconstruction step in the proof of Atobe–Mínguez, *The explicit Zelevinsky–Aubert duality*, Proposition 5.4, p. 398. The projection and induction hypotheses are those collected in `InitialPacking`.

The fields `supported`, `fixed` and `multiplicity` of `InitialDualModels` are three of the hypotheses of the statement. The remaining field `rebuild` is proved for each pair of reduced occurrences $\sigma,\tau$. Write $q=A\sigma$ and $p=A\tau$, and let $c=k-1$ if $y>0$ and $c=k$ otherwise.

## The word on a single class

Suppose the word operator sends $n[q]$ to $m[p]$ with $n,m>0$ and evaluate at each label. At $p$ the coefficient of the word on $[q]$ must be nonzero. At any other label the coefficient times $n$ is zero, so the coefficient vanishes. This proves `one_column` without dividing the Jacquet operator: the word sends $[q]$ to $a[p]$ with $a\neq 0$.

For the empty word, $k=y=0$, the nonzero coefficient forces $q=p$. Then $M'=M$ and $t'=t$ satisfy `Insert`, `Comparison.sub` gives the opposite embedding of $q$, and the coefficient of $[t]$ in $I_b^0[t]=[t]$ is one.

## The theorem at one pair of occurrences

For a nonempty word, `Inputs.models` supplies `Models` at the pair $q,p$. The theorem `InitialPacking.rebuild` then concludes. It is stated for a single pair of occurrences, so that it can be applied in an induction without the hypotheses of `Inputs` at other pairs. Its hypotheses are:

* $\sigma$ is reduced (`InitialReduced`), together with `JacquetProjectionStatement` and `Comparison`;
* `JacquetOccurrence.Outside T b σ`, and equality of the coefficients of $T$'s Jacquet operator of each length $d\ge 2$ on $[\sigma]$ with those of $N_{b,d}$ on $[q]$, transported along $A$;
* `PairRestriction` for $I_b$ at every good tempered occurrence;
* `Models` for $q$ and $p$, and the equality of the word on $[q]$ with $a[p]$ for its nonzero coefficient $a$;
* standard data $(M,t)$ of $p$ with a good tempered endpoint $t$.

The conclusion gives $M'$ with `Insert f b y M M'`, an opposite embedding of $q$ with multisegment $M'$ and good tempered endpoint $t'$, and a nonzero coefficient of $[t']$ in $I_b^c[t]$. The proof of `rebuild` has the following steps.

On a reduced member a present block of length $d\ge 2$ occurs once and its top derivative is absent. Thus `JacquetSpectrum.Top.none_iff` gives zero for the first power of the Jacquet operator of length $d$ on $[\sigma]$. For a missing block use `JacquetOccurrence.Outside`. Transporting the coefficients along the permutation gives `vanishing`: $N_{b,d}[q]=0$ for all $d\ge 2$.

Apply the assumed `JacquetProjectionStatement` to the projected Jacquet quotient of `Models.project` and the single residual class $p$. It gives an occurrence of $q$ in the induction of the ordered word. An occurrence of $q$ with leading singleton $-(i+1)$ would give $N_{b,2i+3}[q]\neq 0$ by `Models.leading`, which `vanishing` excludes. `Transpositions.embedding` now gives decreasing orders and an injection of $q$ into the packed induction. If $y>0$, the order at index one is one, so $k>0$. Then `NegativeStringResult.one_after_first` leaves $k-1$ zero singletons and the segment from zero to $-y$. At $y=0$, `negativeSegments_last` gives exactly $k$ zero singletons. In both cases the packed induction is the one indexed by `endpoints k y` (`packed`).

`Models.order`, applied to $k>0$ when $y>0$, the standard data $(M,t)$ and the opposite embedding of $p$ from `Comparison.sub`, gives an `Ordered` family of maps on the packed induction. Its multisegment $M'$ satisfies `Insert f b y M M'`. Compose the injection of $q$ with these maps. Their common kernel is zero, so some composite is nonzero, and irreducibility of $q$ makes it injective (`select`). This gives an opposite embedding of $q$ with multisegment $M'$ and residual label in the support of $I_b^c[t]$.

That label is the code of a good tempered occurrence $t'$. To see this, `power_support` writes each power of $I_b$ on $[t]$ as the image of the finitely many nonzero terms of the preceding power. By induction on the exponent, all the labels in its support are codes of good tempered occurrences. `PairRestriction` preserves this property from one power to the next.
