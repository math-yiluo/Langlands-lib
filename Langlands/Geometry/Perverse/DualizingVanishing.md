# Two upper bounds and the dualizing complex

Let $X$ be separated of finite type over a perfect field of positive
characteristic different from $\ell$, with topological Krull dimension at
most $d\in\mathbf N$. Write $\omega_X=a_X^!\overline{\mathbf Q}_\ell$ for
`ProEtale.CondensedRing.dualizingComplex'` with the condensed coefficients
used in `Basic`.

`Langlands.Geometry.Perverse.DualizingVanishingStatement` asserts that
`DualizingBound ℓ X b n` holds for any integers $b,n$ with $b+n<-d$.
That bound says that if $B$ has ordinary degrees at most $b$ and $A$ has
middle support bound $n$, every morphism $B\otimes A\to\omega_X$ in the
bounded constructible category vanishes.

The estimate is an internal auxiliary result suggested by smooth purity and
the support condition. On a smooth irreducible stratum of dimension $e$ with
lisse cohomology for the restriction of $A$, the expected ordinary upper
bound for the tensor product is $b+n-e<-2e$. Smooth purity places the
dualizing complex of this stratum in degree $-2e$. The strict inequality is
essential for this argument. Taking $B$ to be the Verdier dual of a lisse
sheaf on a smooth $d$-fold motivates the case $(b,n)=(-2d,d-1)$.
