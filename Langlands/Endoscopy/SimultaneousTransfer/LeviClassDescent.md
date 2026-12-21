# Rational orbits in an invariant geometric Levi class

`leviClassDescent` proves `LeviClassDescentStatement` from
[LeviFibers](LeviFibers.md). This is the geometric descent step for the
restriction of matching sums in Mœglin–Waldspurger, *Stabilisation de la
formule des traces tordue*, vol. 1, I.4.11(i). We give a proof using a
single flag variety and the projection from a parabolic to its Levi.

Let $F$ be a nonarchimedean local field of characteristic zero and
$K=\bar F$. Write $i:M\hookrightarrow P\hookrightarrow G$ for the
inclusion and $j(b)=i(b)z$ for the twisted chart. Use right actions,
writing $r^x=x^{-1}r\alpha(x)$ in $G$ and $b^a=a^{-1}b\beta(a)$ in $M$.
Thus $(r^x)^y=r^{xy}$. The relation between the twists gives
$j(b^a)=j(b)^{i(a)}$. The chart is injective, commutes with extension
of scalars and is Galois equivariant.

Take $p\in M(K)$ with Galois-invariant twisted conjugacy class, and
suppose both $p$ and $j(p)$ are strongly regular. We show that $j$
induces a bijection on rational orbits in the two geometric classes.
The argument requires no initial rational point in either class.

## Regularity of rational representatives

`regularOfConj` works in either group. If $r^x=q$ over $K$, where $r$
is strongly regular and $q$ is rational, conjugation by $x$ intertwines
the twisted adjoint actions at $q$ and $r$. Transporting a preserved
Borel pair by conjugation by $x^{-1}$ proves twisted semisimplicity of
$q$. In `preservedPair`, a pair initially supplied over an algebraic
closure of $K$ is pulled back to $K$ along the inverse field isomorphism.

Represent the full fixed subgroup at $q$ by a closed subgroup $Z$ over
$F$. It is smooth by Cartier's theorem in characteristic zero. Formation
of the fixed subgroup commutes with base change, so the intertwining
isomorphism identifies $Z_K$ with the given full centralizer at $r$.
Commutativity descends by faithful flatness. Compatibility of the identity
component with base change and descent of the torus property show that
$Z^\circ$ is a torus. This gives the required rational regular model.

## The coset of a conjugator

By [the invariant cocharacter construction](LeviSeparation.md), there
is a central cocharacter $\psi$ of $M$ fixed by $\beta$ such that
$\chi=i\circ\psi$ presents $P$. Its centralizer is $i(M)$, also after
base change. The twist relation fixes $\chi$ under the twisted adjoint
action at $z$, and $i(p)$ centralizes $\chi_K$. Thus $\chi_K$ factors
through the full twisted centralizer at $j(p)$. Since that centralizer
is commutative, any of its $K$-points commutes with the image of
$\chi_K$ on every test scheme (`centralizes`). It therefore belongs to
$i(M(K))$. In particular `transporter` gives

$$
j(p)^x=j(p)^y \quad\Longrightarrow\quad xy^{-1}\in i(M(K)).
$$

We next show that if $x\sigma(x)^{-1}\in i(M(K))$ for every
$\sigma\in\operatorname{Gal}(K/F)$, then $x=i(a)g$ with
$a\in M(K)$ and $g\in G(F)$. First, $x^{-1}P$ is a fixed point in
the [flag quotient](../../GroupScheme/Dynamic/FlagQuotientProof.md).
To descend such a point, `descendPoint` factors its map through the
residue field of its image. The residue field embeds into $K$ with
Galois-fixed image and hence maps into $F$. This gives a rational flag.
A local section at that flag lifts it to $h\in G(F)$, so
$u=xh\in P(K)$ by the description of the quotient fibers (`parabolicLift`).

Apply the [Levi retraction](../../GroupScheme/Rational/LeviRetraction.md)
$P\to M$ to $u$, obtaining $a$. Since
$u\sigma(u)^{-1}=x\sigma(x)^{-1}$ already lies in the Levi, the retraction
gives

$$
i(a\sigma(a)^{-1})=x\sigma(x)^{-1}.
$$

Thus $i(a)^{-1}x$ is Galois fixed and descends to $g\in G(F)$
(`leviLift`).

## The three assertions on rational fibers

* If $b=p^v$ is rational then $j(b)=j(p)^{i(v)}$ is rational and
  strongly regular by `regularOfConj`. This proves the image assertion.
* Let $q=j(p)^x$ be rational. Write $\sigma(p)=p^{a_\sigma}$ by
  invariance. Then $j(p)^{i(a_\sigma)\sigma(x)}=q$. Comparing this
  conjugator with $x$ gives $x\sigma(x)^{-1}\in i(M(K))$ for every
  $\sigma$. Factor $x=i(a)g$ as above. Now $j(p^a)=q^{g^{-1}}$ is
  rational. Injectivity and Galois equivariance of $j$ make $p^a$
  Galois fixed, so it descends to $b\in M(F)$. It is strongly regular
  by `regularOfConj`, and $j(b)^g=q$ over $F$.
* Suppose $b=p^v$ and $c=p^w$ are rational and $j(b)^g=j(c)$ with
  $g\in G(F)$. Compare $i(v)g$ and $i(w)$ using `transporter`.
  It follows that $g=i(t)$ for some $t\in M(K)$. Injectivity of $i$
  forces $t$ to be fixed by Galois and hence rational. Equivariance
  and injectivity of $j$ give $b^t=c$ over $F$.
