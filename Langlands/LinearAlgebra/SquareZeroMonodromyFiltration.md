# A square-zero operator with a prescribed filtration

`HasSquareZeroFiltration T N U e i` expresses the following data over a field. The map $e:W\to V$ embeds $W$ as $\ker N$ and $\operatorname{im} N=\operatorname{im}(ei)$ for a map $i:D\to W$. In particular $N^2=0$. Moreover $Te=eU$. This is the linear algebra of the generic Tate module, its inertia invariants and their toric subspace.

The filtration is preserved by simultaneous powers of $T$ and $U$, and by extension of scalars. For the latter, express equality of the two images by exactness with the same quotient map, then use flatness. If the image of $i$ is the $a$-eigenspace of $U$, it follows immediately that $TN=aN$.

Assume $NT=N$. Then $T-1$ lands in the image of $e$. A linear left inverse to $e$ gives a map $p:V\to W$ with $ep=T-1$. Injectivity of $e$ shows that $Up=pT$, and $T$ is the identity on the kernel of $p$. Hence every eigenvalue of $T$ is $1$ or an eigenvalue of $U$. If $W$ is finite-dimensional, $U$ is semisimple and $1$ is absent from its spectrum, the scalar kernel criterion proves semisimplicity of $T$.

The equation $NT=N$ also implies that $N$ kills every eigenspace except possibly that for $1$. Suppose $W$ is finite-dimensional, $1$ is absent from the spectrum of $U$, and $\operatorname{im} i$ is the $a$-eigenspace of $U$ with $a\ne 1$. The lemma `bijOn` proves that $N$ maps the $1$-eigenspace of $T$ bijectively to the $a$-eigenspace. The kernel has no fixed vectors except zero. An $a$-eigenvector lies in $\ker N$ and therefore comes from an $a$-eigenvector of $U$, so it has a preimage $x$ under $N$. To make $x$ fixed, subtract $ew$ with $e(U-1)w=(T-1)x$. This equation is soluble because $U-1$ is injective and hence surjective on $W$.
