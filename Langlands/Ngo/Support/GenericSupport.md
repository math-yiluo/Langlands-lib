# The generic degree of a simple support

In the proof of Theorem 7.3.1 on p. 115 of *Le lemme fondamental pour les algèbres de Lie*, Ngô restricts a simple perverse constituent to an open on which it comes from a shifted local system on its support. `GenericSupportStatement` records the resulting ordinary sheaf, prior to splitting off the constituent in a direct image.

Let $X$ be of finite type over a finite field or an algebraic closure of a finite field of characteristic different from $\ell$. For a simple perverse sheaf $T$ let $Z$ be its closed support. The conclusion gives a natural number $z=\dim Z$ and `GenericSupportForm ℓ T z`. In particular $\mathcal H^{-z}T$ is nonzero. There is an open $U$ of $X$ meeting $Z$ on which this sheaf is the direct image of a nonzero lisse sheaf along a closed immersion with image $U\cap Z$. Its geometric fibres on $U$ are nonzero precisely there.

The degree uses middle perversity. For a factor placed in perverse degree $n$ the shift by $-n$ moves this contribution to ordinary degree $n-z$, as used by `SupportEstimateStatement`.
