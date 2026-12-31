# Compatible linear representatives for spectral cuts

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.3.4 (2), p. 461, give a uniform compact type bound for representatives with fixed finite spectral support. They use coordinate projections on p. 463 and give the application to real K-spaces in IV.3.5, p. 464. `CompactTypeProjectorsStatement` is a derived linear algebra consequence which lifts all finite projections at once to the source tests.

Let $A$ be an indexed family of test spaces as in `CompactTransfer` and $S$ a scalar coordinate transform on their product. Assume that every truncation to finitely many labels is realized by a test. Also assume that for each finite set of labels there is one finite set of tagged compact types such that every test whose transform has this spectral support admits a representative with the same transform and with both left and right types in that bound.

Then there exist `TypeProjectors`. These assign a finite compact bound $\Omega_x$ to each individual spectral label $x$ and a complex linear endomorphism $P_s$ of the test space to each finite set $s$ of labels. For every test $f$,

* $P_s f$ has both compact type bounds in $\bigcup_{x\in s}\Omega_x$ and realizes exactly the truncation of the transform of $f$ to $s$.
* $P_s f$ depends only on the coordinates of $f$ whose labels belong to $s$.
* $P_sP_t f=P_{s\cap t} f$ and $P_s f=\sum_{x\in s}P_{\{x\}}f$.

In particular these are commuting idempotents even on the test space, where the transform may have a kernel. The choice of representatives is algebraic. No continuity of these endomorphisms is asserted.
