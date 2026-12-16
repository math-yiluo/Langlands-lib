# The diagonalizable group dual to the image of a homomorphism

Write $D_A(M)$ for the diagonalizable group over $A$ with character group
$M$. For a homomorphism $f:M\to N$ of abelian groups, write $q$ for the
surjection onto $B=\operatorname{im}(f)$ and $i$ for the inclusion of $B$
in $N$. `Langlands.Ngo.Local.ImageDualStatement` gives the factorization

$$
D_A(N)\xrightarrow{D_A(i)}D_A(B)\xrightarrow{D_A(q)}D_A(M)
$$

of $D_A(f)$ for every nontrivial commutative ring $A$. The first arrow
is flat and surjective. The second is a closed immersion.

In character coordinates, for any commutative ring $R$, a homomorphism
$\kappa:M\to R^\times$ factors uniquely through $q$ exactly when it is
trivial on $\ker(f)$. For an algebraically closed field $K$, this same
condition on $\kappa:M\to K^\times$ characterizes the existence of a
character of $N$ restricting along $f$ to $\kappa$. The latter extension
need not be unique.

This is the general duality calculation behind the image in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §3.9, p. 53, following
Lemma 3.9.6. There $f$ is the map on inertia coinvariants arising from a
connected-centre extension. The factorization and character criteria use
only the underlying homomorphism of abelian groups.
