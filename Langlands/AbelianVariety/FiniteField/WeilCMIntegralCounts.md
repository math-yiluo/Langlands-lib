# Integral local counts for a CM type

Let $X$ be an integer of a CM field $L$ with $X\bar X=p^a$ for a prime $p$ and a positive integer $a$. Write $m_w$ for the exponent of $w$ in $(X)$, and $e_w,f_w$ for the ramification index and residue degree. At each $w$ over $p$, suppose $a\mid m_w f_w$. The natural number `weilCMCount` is the quotient $n_w=m_w f_w/a$, with natural number division at all primes.

For any given field map from the complex numbers into the algebraic closure of the $p$-adics, `exists_cmType_of_integral_counts` constructs a CM type with exactly $n_w$ embeddings inducing each $w$ above $p$. Moreover, if an element $y$ and an exponent $b$ satisfy $|y|_w^{e_w f_w}=|p^b|_w^{n_w}$ at such a prime, then $|X|_w^b=|y|_w^a$ there. Here the bars denote the multiplicative valuations of `HeightOneSpectrum`.

This generalizes the calculation in `WeilCMCountsProof` to allow a factor of $a$ to come from the order of $X$. Taking valuations gives $m_w+m_{\bar w}=ae_w$. The residue degrees at conjugate primes agree, so multiplication by $a$ and cancellation give $n_w+n_{\bar w}=e_w f_w$. The results `harrisPrimeCard` and `cmTypeCounts` now give the type. For the last assertion raise both sides to the positive power $e_w f_w$ and use $an_w=m_w f_w$.
