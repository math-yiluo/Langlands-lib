# The prescribed unit in second adjointness

`Langlands.Aubert.General.CellSecondAdjunctionStatement` is a proposition about
smooth representations of a locally compact nonarchimedean group $G$. Take a
semidirect decomposition $P=M\ltimes N$, with $N$ closed and unimodular in the
sense of `IsUnimodularModulus`, and a closed subgroup $U$ normalized by $M$.
Write $I$ for normalized induction from $P$, $r$ for normalized Jacquet
restriction along $N$ and $R$ for normalized Jacquet restriction along $U$.

The proposition assumes the following data.

* The Levi projection is continuous, $P\cap U=1$, and compact open levels $K$
  with $K\subseteq P(K\cap U)$ are cofinal. The product on $M$ of the inverse
  half character for $U$, the inducing half character for $N$, and the full
  conjugation modulus for $U$ is one. These are the hypotheses used by
  `oppositeCellUnit` for a regular Haar measure on $U$.
* $R$ preserves short exact sequences. There is a natural integral comparison
  $C\colon D_G I\simeq I D_M$ for smooth duality, with its fixed integrating
  measure on a subgroup of $G$.
* An element $g$ has a basis of opposite Iwahori contractions for $(U,M,N)$.
  The natural Jacquet duality $\Psi\colon R D_G\simeq D_M r$ satisfies
  `IsStableLiftDuality` for $g$.

For every such choice, the assertion asks for an adjunction $a\colon I\dashv R$
whose unit is **exactly** `oppositeCellUnit`. Thus for an inducing vector $t$
fixed by $P\cap K$ under the inducing action, its image is the Jacquet class of
the section supported on $PK$ with value $t$ at the identity, divided by the Haar
volume of $K\cap U$. It also asks for a single $c\in\mathbb C^\times$ such that
for every smooth $A$ in the specified universe,

$$R(\iota_{IA})\circ\eta^a_A=c\,\eta^F_A.$$

Here $\iota$ is smooth bidual evaluation and $F$ is
`SmoothRep.frobeniusChainAdjunction`, formed from the first adjunction $r\dashv I$,
$C$ and $\Psi$. This formula permits $c$ to depend on the comparison and measure
data. No admissibility or finite length assumption is imposed.

## Origin

D. Renard, *Représentations des groupes réductifs p-adiques*, 9 July 2026,
VI.9.6, equation (VI.9.6.3), printed p. 202 (PDF p. 208,
`renard-2026-representations-groupes-reductifs-padiques`), gives the chain on
smooth duals and the passage to general smooth targets by exactness. The
prescribed unit and the uniform scalar are an internal refinement. The
motivation is to compare `exists_forall_smoothDualPairing_cellFunction` with
`oppositeCellUnit_app_apply` at simultaneous small levels. The ratio of the
integral cell constant to the radical volume then enters the comparison with
the Frobenius chain. The proposition specifies the desired conclusion.
