# Proof of the descent parametrization

`Langlands.Endoscopy.Weighted.descentParametrizationStatement_holds` proves
`Langlands.Endoscopy.Weighted.DescentParametrizationStatement`, the
statement that the family $\phi(y,Z)=\exp(Z)\,t(y)\eta t(y)^{-1}$ of W4
§5.4 is a descent family that meets every rational class of the locus. The
proof is pure group theory on the twisted space and uses only the
hypotheses of the statement. Conjugation is right conjugation,
$p^g=g^{-1}pg$.

## Auxiliary lemmas

- `descent_conj_left`: $(u\,p)^g=(g^{-1}ug)\,p^g$.
- `descent_conj_one`, `descent_conj_conj_inv`, `descent_conj_inv_conj`:
  $p^1=p$ and conjugation by $g$ and by $g^{-1}$ are inverse.
- `descent_conj_fix`: if $y^{-1}gy$ fixes $\eta$, then $g$ fixes
  $y\eta y^{-1}$.
- `descent_conj_exp`: for $Z\in V$,
  $(\exp(Z)\,p)^g=\exp(g^{-1}\cdot Z)\,p^g$, from the equivariance of
  $\exp$.
- `mem_rationalConjugate_iff`: $n\in$ `rationalConjugate j A y` if and only
  if $n\in j(R)$ and $y^{-1}ny\in A$.
- `descent_mem_map_comap_iff`: $n\in j(j^{-1}(A))$ if and only if
  $n\in j(R)$ and $n\in A$.

## The main proof

Two identities drive the proof. If $y^{-1}gy\in I$ and $Z\in V$, then
$\phi$-points move inside the same component:
$(\exp(Z)\,y\eta y^{-1})^g=\exp(g^{-1}\cdot Z)\,y\eta y^{-1}$, because $I$
fixes $\eta$. And conjugating by $y$ itself gives
$(\exp(Z)\,y\eta y^{-1})^y=\exp(y^{-1}\cdot Z)\,\eta$. Elements of
`transportedClass Γ O y` lie in $V$ since $V$ is $G$-stable and
$O\subseteq V$.

- `le`, `le_levi`, `normal`: $N_y(F)\le I_y(F)$ from $N\le I$;
  $I_y(F)\le M(F)$ because $t(y)\in M$ and $I\le M$; normality is the
  normality of $N$ in $I$ conjugated by $t(y)$.
- `conj` (the injectivity argument of the lemma of §3.8 of Waldspurger's
  *L'endoscopie tordue n'est pas si tordue*, p. 38): let $g\in M(F)$ conjugate
  $\phi(y_1,Z_1)$ to $\phi(y_2,Z_2)$. Then $c=t(y_1)^{-1}g\,t(y_2)$ conjugates
  $\exp(t(y_1)^{-1}Z_1)\eta$ to $\exp(t(y_2)^{-1}Z_2)\eta$. Since $O$ is one
  $N$-orbit there is $x\in N$ with $x\cdot t(y_2)^{-1}Z_2=t(y_1)^{-1}Z_1$, and
  $cx^{-1}$ centralizes $\exp(t(y_1)^{-1}Z_1)\eta$ and lies in $M$; strong
  regularity puts it in $I$, so $c\in I$. As $g^{-1}\in M(F)$ is fixed by
  $\Gamma$ and $t(y_2)=g^{-1}t(y_1)c$, the separation property of
  `TwistRepresentatives` gives $y_1=y_2$, and then $g\in I_{y_1}(F)$.
- `separates`: if $n\in N_y(F)$ conjugates $\phi(y,Z_1)$ to $\phi(y,Z_2)$,
  the first identity and bijectivity of left translation give
  $\exp(n^{-1}Z_1)=\exp(Z_2)$, injectivity of $\exp$ on $V$ gives
  $n^{-1}Z_1=Z_2$, and the separation property of $S(y)$ gives $Z_1=Z_2$.
- `covers`: for $g\in I_y(F)$, the conjugate of $\phi(y,Z)$ is
  $\phi$ at $g^{-1}Z$, which lies in `transportedClass Γ O (t y)`: it is
  $\Gamma$-fixed by compatibility of the actions, and
  $t(y)^{-1}g^{-1}Z=(t(y)^{-1}g^{-1}t(y))\cdot t(y)^{-1}Z\in O$ because $I$
  preserves $O$. The covering property of $S(y)$ then supplies the member.
- `centralizer_le`: an element $g\in M(F)$ centralizing $\phi(y,Z)$ gives
  $t(y)^{-1}g\,t(y)\in M$ centralizing $\exp(t(y)^{-1}Z)\eta$, which lies in
  $I$ by strong regularity.
- The centralizer identity: for $n\in N_y(F)$, $n$ fixes $\phi(y,Z)$ if and
  only if $\exp(n^{-1}Z)=\exp(Z)$, that is, $n^{-1}Z=Z$, by the first
  identity, bijectivity of left translation and injectivity of $\exp$.
- Members lie in the locus by the description of the locus, since
  $t(y)\in Y_\eta$.
- Covering the locus: a point $\exp(Z)\,y\eta y^{-1}$ with $y\in Y_\eta$ has
  $y=g\,t(k)\,a$ with $g\in M(F)$ and $a\in I$. Conjugation by $g$ sends it
  to $\exp(g^{-1}Z)\,t(k)\eta t(k)^{-1}$, since $a$ fixes $\eta$, and
  $g^{-1}Z\in$ `transportedClass Γ O (t k)` because
  $t(k)^{-1}g^{-1}Z=a\cdot y^{-1}Z$. The covering property of $S(k)$ gives
  $Z'\in S(k)$ and $n\in N_k(F)$ with $n\cdot Z'=g^{-1}Z$, and $gn\in M(F)$
  conjugates the point to $\phi(k,Z')$.

The proof uses only the standard axioms `propext`, `Classical.choice` and
`Quot.sound`.

## Source

J.-L. Waldspurger, *À propos du lemme fondamental pondéré tordu*, Math. Ann.
343 (2009), §5.4, p. 152, and the lemma of §3.8 of J.-L. Waldspurger,
*L'endoscopie tordue n'est pas si tordue* (2006 manuscript), pp. 36–38. The
page of `Langlands.Endoscopy.Weighted.DescentParametrizationStatement` fixes
the conventions and compares the hypotheses with these sources. The
geometric half of the §3.8 lemma, that the stable class consists of the points
$\exp(Z)\,y\eta y^{-1}$ with $y\in Y_\eta$ and $Z$ in the rational class at
$y$, enters as a hypothesis of the statement (the description of the locus)
and is not proved here.
