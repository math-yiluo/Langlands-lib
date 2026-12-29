# Multiplicity of a local inner twist

In *A stable trace formula III*, §7, proof of Lemma 7.2, p. 100, Arthur
uses the order of the local invariant of the inner twist to choose the
number of distinguished places. The group used there is the adjoint
group of the quasisplit form. `TwistMultiplicityStatement` gives the
character calculation for any quasisplit connected reductive group $G$
over a nonarchimedean local field $F$.

Let $K$ be a separable closure, $\Gamma=\operatorname{Gal}(K/F)$ and
$M=\pi_1(G)$ the algebraic fundamental group, with action $\rho$. Put
$$
A=(M_\Gamma)_{\mathrm{tors}},\qquad
C=\pi_0\bigl(\operatorname{Hom}(M,\mathbb C^\times)^\Gamma\bigr).
$$
`SchemeH1` uses classes with locally constant cocycle representatives.
The statement gives a bijection $d:H^1(F,G)\to A$ satisfying
`IsReductiveClassMap`, the invariant defined using a $z$-extension, and
an isomorphism $\chi:A\simeq\operatorname{Hom}(C,\mathbb C^\times)$.
For every class $x$ and every fixed dual central point $\kappa$,
$$
\chi(d(x))([\kappa])=\overline\kappa(d(x)),
$$
where $\overline\kappa$ is the character induced on coinvariants. The
neutral class corresponds exactly to the trivial character. The order
$m$ of $d(x)$ is positive, and for every $n\ge 0$ the product of $n$
identical factors $\chi(d(x))([\kappa])$ is one for **all** $\kappa$
if and only if $m$ divides $n$.

The character is obtained by finite biduality from `ReductiveDualityAt`,
which presents components as characters of the local classes. This
calculation takes place in common local coordinates. The choice of
places, comparison of local data, and global realization of the inner
twist are separate steps.
