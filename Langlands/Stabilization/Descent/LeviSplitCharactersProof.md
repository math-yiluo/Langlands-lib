# The relative kernel after passage to split lattices

`leviSplitCharacters` proves `LeviSplitCharactersStatement`. The point
of the comparison in Mœglin–Waldspurger I.3.3 (2) and VI.6.2 is that
the relative torus supplies one lattice while the split determinant
can be computed using another.

Write $\Gamma$ for the absolute Galois group. A permuted basis of $X$
gives torsion-free coinvariants $X_\Gamma$ by
`CoinvariantsNorm.eq_zero_of_smul_eq_zero_of_permuted`. They are finitely
generated as a quotient of a finite free group, hence free over
$\mathbb Z$. The action on $M_M$ has finite image because its open
kernel has finite index in the compact group $\Gamma$. Thus
`CoinvariantsNorm.injective_of_finite_range` gives injectivity on the
left, and `Representation.Coinvariants.rightExact_of_descent` supplies
the rest of the exact sequence

$$0\longrightarrow X_\Gamma\xrightarrow{j}Y\xrightarrow{t}Z
\longrightarrow 0,\qquad Y=(M_M)_\Gamma,\quad Z=(M_G)_\Gamma,$$

where $j$ and $t$ are the maps induced by $i$ and $p$.

Let $T$ and $S$ be the torsion subgroups of $Y$ and $Z$, so that $Y/T$
and $Z/S$ are the two split lattices. Since $t(T)\subset S$, the map
$t$ descends to a surjection $q:Y/T\to Z/S$. The composite of $j$ with
projection to $Y/T$ takes values in $\ker q$. It is injective: if
$j(x)$ is torsion, then $j(nx)=0$ for some $n>0$, so $nx=0$ because $j$
is injective, and $x=0$ because $X_\Gamma$ is torsion-free. For any
element of $\ker q$ choose a lift $b$ in $Y$. Then $t(b)$ lies in $S$.
Taking the absolute value of a nonzero annihilator gives a positive $n$
with $nb$ in $\ker t$, hence in the image of $j$. Consequently the
induced map $f:X_\Gamma\to\ker q$ becomes bijective after tensoring
with $\mathbb Q$, by `rationalization_injective` and
`rationalization_surjective_of_multiples` in
`Langlands.LinearAlgebra.RationalFiniteIndex`.

The twists commute with $q$. Every element of the Levi split lattice is
the image of some $z\in M_M$. On it the descent law `B.descends` rewrites the Levi twist as
the image of the Levi pullback of $z$, and the hypothesis on $p$ and
the Levi pullback identifies the image of that element under $q$ with
the ambient twist of the image of $z$. Hence the Levi twist maps
$\ker q$ onto itself, and its restriction is the twist $u$. The
hypothesis on the relative twist, applied to a representative in $X$
of $\theta$ of a class, gives $f\circ\theta=u\circ f$.

Over $\mathbb Q$ the resulting isomorphism intertwines the two maps
$1-\theta$ and $1-u$, so it identifies their kernels and induces an
isomorphism on the quotients by them. The maps on those quotients are
conjugate. Their determinants agree by `LinearMap.det_conj`, and taking
absolute values gives the stated identity.
