# Arithmetic weight bounds for direct images and pullback

Fix a finite field $k$, a prime $\ell$ different from its characteristic, an embedding $\iota:\overline{\mathbf Q}_\ell\to\mathbf C$, and a real number $w$. Let $f:X\to Y$ be a separated morphism of finite type between separated schemes of finite type over $k$. For bounded constructible arithmetic complexes, `ArithmeticDirectBoundsStatement` gives the following implications.

* If $L$ has weights at most $w$ on $Y$, then $f^*L$ has weights at most $w$ on $X$.
* If $K$ has weights at most $w$ on $X$, then $Rf_!K$ has weights at most $w$ on $Y$.
* If $K$ has weights at least $w$ on $X$, then $Rf_*K$ has weights at least $w$ on $Y$.

These are the pullback and direct image clauses of Beilinson, Bernstein and Deligne, *Faisceaux pervers*, Astérisque 100 (1982), Stabilités 5.1.14 (i) and (i*), p. 128. The upper bound tests the canonical Weil realization with the real threshold $w$ and the lower bound tests its Verdier dual with threshold $-w$. The functor `boundedConstructibleLowerShriek` uses the chosen compactification, and `push` takes a `PushStable` witness to restrict ordinary derived direct image to bounded constructible complexes.
