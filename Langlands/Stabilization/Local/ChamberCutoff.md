# Combinatorial functions on the affine height space

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VIII.1.1, printed pp. 935–936 (PDF pp. 375–376), formulas (1)–(5)
and the intervening averaging and transport formulas. The identifier is
`moeglin-waldspurger-2016-twisted-stabilization-2`, SHA-256
`d74be9abd1d0adad3a89ac125e960dcfb0015fcbaececfe450ce2269c4dbef83`.

## Chambers

Take affine coordinates on $\widetilde{\mathcal A}_{\widetilde M}$ with
translation space $a=\mathcal A_{\widetilde M}$ in a real Euclidean space
$E$. A finite set $R$ of vectors represents the root forms on $a$ by
restriction of the inner product. One can take $a=E$ and use the roots of
$A_{\widetilde M}$ directly. `GMFamily.parabolics R a` indexes the distinct
sets $P$ of roots positive at regular points of $a$. Roots zero on $a$
never enter $P$. No crystallographic or reflection axiom is imposed.
`Positive` and `DualPositive` express the two inequalities on p. 935,
\[
 \langle r,X\rangle>0,\qquad \nu(\check r)>0
 \quad(r\in P),
\]
respectively. The latter takes the coroot representatives as input. In
application these must be on the associated positive rays. No normalization
of their lengths is needed for positivity.

## The partition and its transformations

`ChamberCutoffStatement` combines three statements.

* `PartitionStatement` assumes $R$ is closed under negation.
  `IsPartition` requires $0\leq\omega_P\leq1$, the support condition (1)
  $\omega_P(X)\ne0\Rightarrow X-X_P\in\mathcal A_P^+$ for some fixed
  $X_P$ per chamber, and (2) $\sum_P\omega_P(X)=1$ everywhere.
  `equalShare` divides one equally among the closed chambers incident at
  $X$ and assigns zero to the rest. This explicit choice for existence
  treats all walls at once. The statement also gives (1) for the closure
  of the nonzero locus, allowing a new translation, and (3) for **every**
  such partition, namely $\omega_P=1$ on some $Y_P+\mathcal A_P^+$.
* `SymmetryStatement` applies to any partition. For a finite group $W$
  acting on the chambers and the affine space compatibly with positivity of
  differences, the functions
  \[
   |W|^{-1}\sum_{w\in W}\omega_{wP}(wX)
  \]
  form an equivariant partition as in (4). Affine translations are allowed
  in the action on points. For $S\subseteq R$, `restrictChamber` takes
  $P$ to $P\cap S$. `restrictWeights` gives (5),
  $\omega'_Q=\sum_{P\cap S=Q}\omega_P$. This is again a partition, and
  equivariance descends whenever intersection intertwines the actions.
  For a smaller ambient Levi space the set $S$ records its roots and the
  chamber map represents $\widetilde P\mapsto\widetilde P\cap\widetilde L$.
* `TransportStatement` applies to identifications $e,t$ of chambers and
  points preserving positivity of differences. Inverse substitution gives
  $\omega'_{Q}(Y)=\omega_{e^{-1}Q}(t^{-1}Y)$, a partition satisfying
  $\omega'_{eP}(tX)=\omega_P(X)$. For an equivariant partition this is
  independent of the identifications when both inverse maps change by
  the same $w\in W$.

These statements isolate the combinatorial argument. In (4) the intended
$W$ is $N_{G(F)}(\widetilde M)/M(F)$ and the identifications come from
conjugation. The realization of parabolic spaces as chambers, the actual
normalizer action and the compatibility of these identifications are
separate group-theoretic inputs. The functions $\omega_P$ have no character
factor and are distinct from the unitary character of $G(F)$.
