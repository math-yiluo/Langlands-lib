# Extension from the Levi level

This is an auxiliary surjectivity argument for the spherical constituent problem
of Labesse (1990, Proposition 6, pp. 523–524). It derives the extension from the
Iwasawa hypotheses, the Borel covariance law and local constancy.

Suppose a Borel embedding from $L$ into a Hausdorff group $G$ pulls the ambient
Borel $P$ back to the Levi Borel. Write $K_L,K$ for the levels. For a section $f$
on $L$, take the triples $(x,p,y)$ in $K_L\times(P\cap K)\times K_L$ with
$f(x)\ne f(y)$. Local constancy makes this a closed subset of a compact product.
Its image under $(x,p,y)\mapsto e(x)^{-1}p^{-1}e(y)$ misses the identity by
covariance and triviality of the inducing character on the Levi Borel level.
Thus some open subgroup $J\le K$ misses the image. This proves that $f$ on
$K_L$ factors through the restriction of the double coset map to $P\backslash G/J$.
Indeed, any left factor relating two such representatives must belong to $P\cap K$.

Extend the resulting values by zero to all double cosets. `levelSection`
multiplies the pullback of this function by the normalized spherical vector,
which equals one on $K$. Its restriction agrees with $f$ on $K_L$, hence on
$L$ by Iwasawa decomposition. This proves `restrictIntertwining_surjective`.
