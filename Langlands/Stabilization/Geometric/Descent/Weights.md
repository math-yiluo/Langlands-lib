# Weights and local subgroups for geometric descent

The conventions are those of James Arthur, *A stable trace formula II.
Global descent formulas* (`arthur-stable-trace-formula-II`), §1 pp. 12–14,
(1.4), (1.5) and (1.7). See also *A stable trace formula I. General
expansions* (`arthur-stable-trace-formula-I`), §2
pp. 27–28, (2.4) and the explanation of the compact subgroup condition.

## Ellipticity

In a connected reductive group $Q$ over a characteristic zero field $F$,
let $x\in Q(F)$ be a semisimple representative and $D$ its connected
centralizer. We use the split-centre convention for $F$-ellipticity.
`IsElliptic` tests the inclusion of the split centre of $D$ in the centre
of $Q$ on all $F$-cocharacters. That is, every $F$-homomorphism
$\mathbb G_m\to D$ central in $D$ must remain central in $Q$. Centrality is
scheme-theoretic. If all the central cocharacters of $D$ are trivial this
holds because the zero homomorphism is central. Semisimplicity is a
condition on the representatives to which the test is applied.

## The rational indicator and the choice in (1.5)

Take $F$ a number field, a finite set $S$ of places and $q:G\to Q=G/Z$.
`Levels` specifies a subgroup at each completion. Use `quotientLevels q K`
for the image $\bar K_v=q(K_v)$ of each chosen maximal compact subgroup.
`invariantWeight` for this family is one just when $x$ is elliptic and some
$a\in Q(\mathbb A_F)$ satisfies
$$
a_v x a_v^{-1}\in\bar K_v\qquad (v\notin S).
$$
It is zero otherwise. The inside components of the conjugator are unrestricted,
so this test uses only the projection away from $S$. `localSection` evaluates
an actual diagonal point. The definitions also accept general subgroup families.

For `CentralQuotient.exists_conjugator`, assume a central induced torus and
$x\in\bar K_v$ almost everywhere. Lift $a_v$ through $q$ at each exceptional
place by `inducedTorusQuotientPointSurjectivity` over the completion. Choose
the identity wherever $x\in\bar K_v$. A family equal to one off a finite set
glues to an adelic point $g$ of $G$, and $q(g)$ satisfies the same test. This
requires no global surjectivity theorem on adèles.

With $G_x=q^{-1}(D)$, `descendantLevels` is the inverse image of $K_v$ by
the inclusion followed by conjugation by $g_v$. Thus its membership lemma
gives exactly the local intersection
$$
K_{x,v}=g_v^{-1}K_vg_v\cap G_x(F_v)
$$
used outside $S$ in (1.5). Hyperspeciality and independence up to conjugacy
under the admissibility hypotheses are additional assertions.

## Stable descent

Use a representative $x$ of the stable class in the quotient on the
quasi-split side with the prescribed quasi-split connected centralizer.
`stableIndicator` tests ellipticity and containment in **some** compact
subgroup of $Q(F_v)$ at each $v\notin S$. `stableWeight` multiplies that
indicator by the factor of $G$ and the inverse factor of $G_x$. These two
factors are attached to the groups over the quotient, with the central
torus retained. The function takes explicit maximal torus and simply
connected derived cover choices for each group, as in
`GroupScheme.AlgebraicFundamentalGroup.Choice`.

The arithmetic expression `tamagawaFactor` uses the Galois module
$\pi_1(H)$ of the group $H$ as character module of $Z(\widehat H)$. It
computes `Coefficient.tauOne`, the order of the components of the fixed dual
centre divided by the order of the kernel of localization in degree one.
See Kottwitz, *Stable trace formula. Cuspidal tempered terms*
(`kottwitz-1984-cuspidal-tempered-terms`), §3.4.1 p. 621 and §5 (5.1.1)
p. 625. Arthur II p. 14 explicitly identifies the relative number with the
absolute Tamagawa number for (1.7), using the Tamagawa number one theorem
for the simply connected cover. This is where the arithmetic comparison is
needed. These definitions make no volume comparison or finiteness assertion.
The Galois cohomology expression uses number fields in `Type` and the
rational values are cast to complex scalars in the weights.
