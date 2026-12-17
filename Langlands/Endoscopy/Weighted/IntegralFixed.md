# Fixed hyperspecial cosets

Let $G$ be a connected reductive group over a characteristic-zero
nonarchimedean local field $F$ with residue characteristic $p$, satisfying
`WaldspurgerGroupBound F G`. Let $M$ be a reductive model over
$\mathcal O_F$ and $K=M(\mathcal O_F)$, viewed inside $G(F)$ via its
specified generic identification. Let $\alpha$ be an automorphism of $G$
of finite order prime to $p$ extending to an automorphism of $M$.
In particular $\alpha$ preserves $K$.

`IntegralFixedStatement` has two conclusions for any neutral representative
$i:D\to G$ of the fixed subgroup, as defined in `PrimeToFixed`.
Write $j$ for the induced map on rational points.

1. There is a reductive integral model $N$ of $D$ with a closed subgroup
   map $N\to M$ extending $i$ and
   $N(\mathcal O_F)=j^{-1}(K)$. The equality of subgroups uses the
   specified generic identifications of both models. For a closed
   subgroup map it also follows from
   `IntegralModel.Hom.integralPoints_eq_comap`.
2. If $x\in G(F)$ satisfies $x^{-1}\alpha(x)\in K$, then $x=j(d)k$
   for some $d\in D(F)$ and $k\in K$. Equivalently every fixed coset
   $xK$ has a representative in $j(D(F))$.

The sources are Waldspurger, *À propos du lemme fondamental pondéré tordu*,
§§4.3–4.4, pp. 142–145, and *L’endoscopie tordue n’est pas si tordue,
intégrales orbitales*, manuscript Lemma 5.5, pp. 63–64, and Lemma 5.7(i),
pp. 65–66. In that application, $\eta$ belongs to the twisted hyperspecial
set and $\alpha$ is conjugation by $\eta$. The condition
$x^{-1}\eta x\in K\eta$ is precisely $x^{-1}\alpha(x)\in K$. The
manuscript first obtains the coset assertion over the maximal unramified
extension and uses the hyperspecial intersection for descent.

The automorphism formulation and the closed map of models are derived
strengthenings of the pointwise assertions in those passages. The model
extension is an explicit hypothesis about $\alpha$. Its construction from
a twisted hyperspecial space is a separate matter. No support condition
is imposed on $x$ beyond the displayed membership test. The module
states these results without proving them.
