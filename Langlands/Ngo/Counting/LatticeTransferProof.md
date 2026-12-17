# Inverse pullback along a lattice refinement

`latticeTransfer` proves [LatticeTransferStatement](LatticeTransfer.md).
Write $q'\colon G\to Q'$ and $q\colon G\to Q$ for the group quotients
and $\pi'\colon X\to Y'$ and $\pi\colon X\to Y$ for the orbit quotients
by $L'\subseteq L$, respectively.

For the given finer orbit quotient, `latticeRefinement` gives a unique
$r\colon Y'\to Y$ with $r\circ\pi'=\pi$ and proves finiteness for every
such $r$. Fix one. By `latticeTransition` there is a finite étale
surjection $f\colon Q'\to Q$ with $f\circ q'=q$. The same theorem gives
both equivariance of $r$ over $f$ and the torsor property for the action
of $\ker f$ on $Y'$. Thus `etaleTransfer` applies.

To use its character comparison, let $h=f(\bar k)$. By `latticeGroup`,
any $p\in Q'(\bar k)$ lifts to $g\in G(\bar k)$ under $q'$. Agreement of
the characters on $G(\bar k)$ gives
\[
  \chi'(p)=\chi'(q'(g))=\chi(q(g))=\chi(h(p)).
\]
The last equality uses associativity of composition on point morphisms
and $f\circ q'=q$. Extensionality now identifies $\chi'$ with $\chi\circ h$.

After this substitution, the character part of `etaleTransfer` gives
linear equivalences $e_i$ from the finer character spaces to the coarser
ones. They satisfy $r^*e_i(v)=v$ on geometric compactly supported
cohomology and intertwine any given restrictions of the model Frobenius
operators. For a second family $e'_i$, the inverse pullback equation gives
$r^*e'_i(v)=v=r^*e_i(v)$. The injectivity part of `etaleTransfer` yields
equality of the underlying classes. Extensionality for subtypes, linear
equivalences and functions then gives equality of the families.
