# Proof of the residual packet data in a proper tempered induction

The theorem `Langlands.Endoscopy.Tempered.signedResidualPacket` proves
[`SignedResidualPacketStatement`](SignedResidualPacketStatement.md) in all
universe parameters `u v w i g r o a j t q`, for the type exactly as stated
there. The proof uses only the standard axioms `propext`,
`Classical.choice` and `Quot.sound`.

The statement is a derived step in the argument of Atobe, Gan, Ichino,
Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered
A-packets of classical groups* (arXiv:2410.13504v3): the generic member of
the Levi packet and the passage to the connected group in Appendix D.2,
pp. 181–182, and the character identity ECR2 of §1.6, p. 22. The Lean
proof below is a deduction from the hypotheses of the statement and the
following results of the Library:

* `residualGenericOrbits` (module
  `Langlands.Endoscopy.Tempered.ResidualGenericOrbitsProof`), which proves
  [`ResidualGenericOrbitsStatement`](ResidualGenericOrbitsStatement.md):
  from the strong generic member property on a selection meeting every
  restriction, the connected labels of all generic summands are trivial,
  the identity representative forces $s$ into the plus subgroup in even
  orthogonal type, and for $\epsilon\ne1$ the strong property holds on the
  whole connected family;
* `outerGenericFiber` (module
  `Langlands.Endoscopy.Tempered.OuterGenericFiberProof`), which proves
  [`OuterGenericFiberStatement`](OuterGenericFiberStatement.md): from the
  connected datum, smaller ECR2 and the detecting tests, exactly two full
  occurrences are generic and the paired action of the outer
  representative fixes every Whittaker functional;
* `PacketTable.sArthur_eq_zero` (module
  `Langlands.Endoscopy.Classification.LocalAubertTransfer`): at a tempered
  key presented by the table the Arthur element vanishes;
* `ProperInduction.smaller` and `ProperInduction.gl_smaller` (module
  `Langlands.Endoscopy.Classification.ProperInduction`): the residual group
  is strictly smaller than the ambient group and every general linear block
  has dimension smaller than the ambient degree.

## Notation

Write $x$ for the ambient key, $p$ for the proper induction and $y$ for its
residual key `p.residual`. Let $H$ be the identity component subgroup
`residualGroup B y` of the full group $G$ of $y$, and let $N\le H$ with the
character $\psi$ be the datum of the statement. Put $U=N\cap H$, as the
subgroup `N.subgroupOf H` of $H$, let $d:U\simeq N$ be the isomorphism
`Subgroup.subgroupOfEquivOfLe hN`, and put $\chi=\psi\circ d$. For an
occurrence $k$ of the residual packet write $\pi_k$ for `packetRep B y k`
and $\pi_k|_H$ for its restriction `residualRep B y k`.

## Step 1: temperedness and the degree conditions

Since $x$ is presented and tempered, the second component of
`B.Presents x` gives Arthur dimension one on every block of $x$. By
`p.blocks` the blocks of $x$ are the blocks of $y$, the general linear
blocks `p.gl k` and their dual conjugates, as a sum of multisets. Hence
every block of $y$ and every `p.gl k` has Arthur dimension one. The
presentation of $y$, contained in `B.Paired y`, read in the converse
direction, shows that $y$ is tempered. `PacketTable.sArthur_eq_zero` then
gives `(B.P y).sArthur = 0`. The strict bounds `y.G.Smaller x.G` and
`B.C.dim (p.gl k) < x.G.degree` are `ProperInduction.smaller` and
`ProperInduction.gl_smaller`.

## Step 2: the connected input

Unpack `ResidualSelection`: every $z\in G$ is $z=eh$ with $h\in H$ and $e$
preserving $(N,\psi)$ (`Outer.Preserves`); the splittings $S_k$ of
$\pi_k|_H$, the family $\rho$ with tags, equivalences and labels; and the
selection `pick` with `Generic.SmoothStrong U χ` on it.

A representative $e$ that preserves $(N,\psi)$ also preserves $(U,\chi)$:
given $u\in U$, take $v\in N$ with $e\,d(u)=v\,e$ and $\psi(v)=\psi(d(u))$;
then $u'=d^{-1}(v)$ satisfies $e\,u=u'e$ and $\chi(u')=\chi(u)$. This is
the private lemma `onRestriction`. All hypotheses of
`residualGenericOrbits` are now available for $U$, $\chi$, the splittings
and the selection. It gives

* (labels) every tag $c$ with a nonzero $(U,\chi)$-functional on $\rho_c$
  has label $1$ at every connected element;
* (plus) if $\epsilon=1$ and the group is even orthogonal, then
  $s\in A^+$, the plus subgroup `(B.P y).family.plus`;
* (strong) if $\epsilon\ne1$, then `Generic.SmoothStrong U χ ρ label` holds
  on the whole family.

## Step 3: full signs on the connected elements

Let $\ell\ne0$ be an $(N,\psi)$-functional on $\pi_k$. The same linear
form is a $(U,\chi)$-functional $\omega$ on $\pi_k|_H$, since
$\omega(\pi_k(u)v)=\ell(\pi_k(d(u))v)=\psi(d(u))\ell(v)=\chi(u)\omega(v)$.

A nonzero functional on $\pi_k|_H$ is nonzero on some summand of $S_k$
(the private lemma `hasOnSummand`): otherwise each pullback
$\omega\circ\mathrm{inc}_l$ vanishes, and the decomposition
$v=\sum_l\mathrm{inc}_l(\mathrm{proj}_l\,v)$ of `Splitting.total` gives
$\omega(v)=\sum_l(\omega\circ\mathrm{inc}_l)(\mathrm{proj}_l\,v)=0$.
So the summand $l$ of $S_k$ has a nonzero $(U,\chi)$-functional. By
`Whittaker.hasFunctional_iff_of_equiv`, applied to the given equivalence of
this summand with $\rho_{\mathrm{tag}(k,l)}$, so does
$\rho_{\mathrm{tag}(k,l)}$. By (labels) its label is $1$ at every connected
element $z$, and the label identity of the selection equates that label
with `B.sign y k z`. Hence `B.sign y k z = 1` for every full occurrence
$k$ with a nonzero $(N,\psi)$-functional and every
$z\in$ `ConnectedElements B y`. This is the fifth conclusion.

## Step 4: the identity representative

Suppose $\epsilon=1$. If the group is even orthogonal, (plus) gives
$s\in A^+$, so in both cases of the hypothesis
`B.C.kind (B.P y).group = .evenO ∨ s ∈ (B.P y).family.plus` one has
$s\in A^+$. Step 3, applied to $z\in A^+$, which is a connected element,
gives the first branch of `SignedResidualGeneric`.

For the functional equation let $\ell$ be an $(N,\psi)$-functional on
$\pi_k$. If $\ell=0$ both sides vanish. Otherwise $\pi_k$ has a nonzero
functional. By (plus), $s$ is a connected element. Step 3 gives
`B.sign y k s = 1`, and since $\pi_k(1)$ is the identity,
$\ell\circ(1\cdot\pi_k(1))=\ell$.

## Step 5: an outer representative

Suppose $\epsilon\ne1$. The hypothesis of the statement gives positive
residual degree, injectivity of the full pairing and
`DetectsOuterGeneric B y D s ε N ψ`. The first alternative of
`ResidualComponent` has $\epsilon=1$, so the second holds: the group is
even orthogonal, and there is $e\notin H$ with $e^2=1$ and
$\epsilon=e$ if $s\notin A^+$, $\epsilon=1$ if $s\in A^+$. As
$\epsilon\ne1$, $s\notin A^+$ and $\epsilon=e$.

Apply `outerGenericFiber` with $G$ the ambient group `x.G`, the numerical
proper Levi `p.levi`, whose residual group is `y.G`, the smaller tempered
ECR2 hypothesis of the statement, the key $y$ (tempered with zero Arthur
element by Step 1, of positive degree, even orthogonal, paired, with
injective pairing), the elements $s\notin A^+$ and $\epsilon=e$, the
homomorphism $d^{-1}:N\to U$, which is surjective, has
$(d^{-1}n:G)=n$ and satisfies $\chi(d^{-1}n)=\psi(n)$, the detecting
tests, the splittings, the tagged family and labels of the selection, and
(strong) from Step 2. It gives two distinct full occurrences $a\ne b$
such that $\pi_k$ has a nonzero $(N,\psi)$-functional exactly when $k=a$
or $k=b$, and the functional equation
$\ell\circ(\texttt{B.sign y k s}\cdot\pi_k(\epsilon))=\ell$ for every
occurrence $k$ and every $(N,\psi)$-functional $\ell$ on $\pi_k$.

The two generic occurrences, together with the even orthogonal type,
`B.Paired y`, $s\notin A^+$, $\epsilon\notin H$, $\epsilon^2=1$ and the
detecting tests, form the second branch of `SignedResidualGeneric`.
The functional equation is the last conclusion.
