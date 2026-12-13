# Purity for a similitude with filtered monodromy

Let $g,h$ be complex points of a similitude group with multipliers $q>1$ and $1$, respectively, where $q$ is a natural number. Suppose the complex algebra with involution is semisimple and has a faithful finite-dimensional realization $\varphi$. Put $T=\varphi(g)$ and $N=\varphi(h)-1$ using the underlying algebra units.

`HasFilteredMonodromy` combines the square-zero filtration for $T,N$ with `HasSemiabelianWeights` for the action $U$ on $\ker N$. In particular $U$ is semisimple with no eigenvalue $1$, its $q$-eigenspace gives the image of $N$, and its other eigenvalues have weight one.

`AlgebraicRepresentation.isWeilNumber_of_filteredMonodromy` applies to a finite-dimensional algebraic representation over an infinite ground field with rational scalar weight $w$. Under these hypotheses, if $h$ acts trivially in the representation then every eigenvalue of the coefficient action of $g$ is a Weil number of weight $w$ for $q$.

Write $X=h-1$ in the algebra. Since $\operatorname{im} N\subseteq\ker N$, faithfulness implies $X^2=0$. The inverse of $1+X$ is $1-X$, which is also the adjoint of $h$ by the multiplier equation. Thus $X^*=-X$. The toric eigenvalue gives $TN=qN$, hence $gX=qX$. Taking adjoints and substituting $g^*=qg^{-1}$ gives $Xg=X$ and therefore $NT=N$.

The square-zero filtration lemmas now give semisimplicity of $T$, weight one away from $q,1$, and a bijection by $N$ from the $1$-eigenspace to the $q$-eigenspace. The other eigenspaces are killed by $N$. The paired projector construction of `SimilitudeSpectralMonodromy` produces a square-zero pair with upper element $X$. Its upper point at parameter one is exactly $h$, so `isWeilNumber_of_hasEigenvalue_semistableSimilitude` gives the coefficient weight.
