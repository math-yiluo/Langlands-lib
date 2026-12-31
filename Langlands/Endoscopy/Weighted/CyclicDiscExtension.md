# Formal discs in cyclic coefficient coordinates

Let $k\subset K\subset\Omega$ be a tower with $k,K$ finite,
$[K:k]=n+1$, and $\Omega$ algebraic over $k$ and algebraically closed.
Write $F$ for arithmetic Frobenius relative to $k$. For $0\le i\le n$,
write $\phi_i:K\to\Omega$ for the embedding indexed by `CyclicDisc.embeddings`.
Then `untwist_tmul` gives

$$F^{-i}\bigl(\operatorname{branch}_i(x\otimes y)\bigr)=\phi_i(x)y.$$

Indeed the branch is obtained from the embedding coordinate by applying
$F^i$, so the automorphisms cancel. Setting $y=1$ gives `untwist_left`.
The automorphism $F^{-i}$ acting on coefficients gives isomorphisms
`untwistDisc` and `untwistPuncture` of the underlying schemes of power
and Laurent series over $\Omega$. They respect the inclusion by naturality
of `Loop.puncture`.

Let $X$ be a scheme over $k$ and $d$ a `FormalDisc` over $K$ for $X$.
Use `Nonstandard.MarkedDisc.extend` along $\phi_i$ to obtain `extended`,
a formal disc over $\Omega$. Its centre is the original centre composed
with $\operatorname{Spec}(\phi_i)$, by `extended_point`.

`extended_map` identifies its map to $X_\Omega$ with the family disc
map on coefficients $K\otimes_k\Omega$ precomposed by the disc map of
`CyclicDisc.projection` and, on the source, `untwistDisc`. To compare the
two maps to the pullback, first project to $\operatorname{Spec}\Omega$.
The tensor identity on $1\otimes y$ gives the ordinary constant series
map. Projecting to $X$ instead yields the map of power series induced by
$\phi_i$, followed on spectra by the original disc map, by `untwist_left`.
