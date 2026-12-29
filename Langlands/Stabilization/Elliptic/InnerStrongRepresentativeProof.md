# Rational strongly regular elliptic representatives in a quasi-split inner form

`innerStrongRepresentativeExistence` proves `InnerStrongRepresentativeExistenceStatement`.
Let $F$ be a number field, let $K=\bar F$, and write $\psi:J_K\to G_K$ for the given
inner identification. Let $T$ be the centralizer torus of the given representative $r$
and let $p\in T(F)$ be its point, with image $\gamma\in G(F)$. The proof first finds
$x\in J(F)$ in the geometric conjugacy class of $\psi^{-1}(\gamma)$. It then transports
the centralizer data to $x$.

## Matching the tori

Write $d=\psi^{-1}$. If $\sigma(\psi(z))=u\psi(\sigma z)u^{-1}$, substituting
$z=d(w)$ gives
$$
\sigma(d(w))=d(u^{-1})\,d(\sigma w)\,d(u^{-1})^{-1}.
$$
Thus $d$ itself defines an inner identification (`exists_inverse`). Choose a maximal
$F$-torus $B$ in $J$ using `nonempty_choice`. Write $i_T$ and $i_B$ for the torus
inclusions. By `Singular.exists_matchesTori` there is an isomorphism
$f:T_K\to B_K$ for which $i_B\circ f$ is conjugate to $d\circ i_T$ in $J_K$.

The lemma `comparison` shows that for each $\sigma\in\mathrm{Gal}(K/F)$,
$\sigma(f)\circ f^{-1}$ on $B_K$ is induced by conjugation by a point of $J(K)$.
Indeed, `GeometricTwist.isInnerGeometric` and `Singular.MatchesTori.exists_galois`
provide another matching $s$ with
$$
s\circ\sigma(\nu)=\sigma(f\circ\nu)
$$
for each cocharacter $\nu$ of $T_K$. By `GaloisConj.galoisRepresentation_comp`,
$\sigma(f)$ satisfies the same identity. Every cocharacter is of the form
$\sigma(\nu)$, and cocharacters determine maps out of the split torus $T_K$.
Hence $s=\sigma(f)$. Comparing the two matchings by
`Singular.MatchesTori.exists_isConjugationComparison` proves the claim.

## The rational point and its centralizer

Since $J$ is quasi-split and the derived group in every choice for $J$ is simply
connected, `TwistedTorusTransferProof.exists_conj_extendSection` gives a single
$h\in J(K)$ conjugating the images under $i_B\circ f$ of all points of $T(F)$
into $J(F)$. Apply this to $p$ to obtain $x=h\,i_B(f(p))\,h^{-1}$. In `point`,
evaluating the matching at $p$ gives geometric conjugacy of $d(\gamma)$ and
$i_B(f(p))$. The proof uses `baseChangeBasePointsEquiv_baseChangeSectionHom`
and `TwistedElliptic.InnerFormCochain.geomIso_toBaseChangeIso` to identify this
calculation on base-changed groups with the action on $K$-points in the statement.
Transitivity and symmetry give the conjugacy of $x$ to $d(\gamma)$ in `rational`.

Apply `innerCentralizerTransport` to $d$, $r$ and $x$. Quasi-splitness gives
connected reductivity of $J$ and hence the required `Nonempty (Choice F J)`.
The result supplies a strongly regular elliptic representative $y$ of $J$ with
$y.\mathrm{element}=x$. Applying $\psi$ to the conjugacy gives the required
conjugacy of $\psi(y.\mathrm{element})$ to $\gamma$ in $G(K)$.

## Relation to the sources

The rationality step uses the transfer of a maximal torus on rational points,
as in Kottwitz, *Rational conjugacy classes in reductive groups* (1982),
Corollary 2.2, p. 788. The Lean transfer lemma uses the additional hypothesis
on the derived group. This proves the needed instance of rationality directly
in the strongly regular setting of the [statement](InnerStrongRepresentative.md).
Kottwitz's Theorem 4.1, pp. 790–791, treats all Galois-stable semisimple classes.
For noncentral strongly regular elliptic elements the conclusion here supplies
the representatives needed to index the sum in Kottwitz, *Stable trace formula:
elliptic singular terms* (1986), §9.6, formula (9.6.1), p. 394.
