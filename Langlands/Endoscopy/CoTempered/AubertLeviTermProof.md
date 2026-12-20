# The GL factor of the input to a Levi Aubert summand

`Langlands.Endoscopy.CoTempered.AubertLevi.cuspidalTerm` proves
[`AubertLevi.CuspidalTermStatement`](AubertLeviTermStatement.md). Write
$A=\mathrm{GL}_n(E)$, $e:G\simeq A\times H$ and $j(a)=e^{-1}(a,1)$.
Under the block condition on $P=M\ltimes U$, suppose an irreducible
supercuspidal $\rho$ of $A$ occurs as a subquotient of the restriction along
$j$ of the admissible normalized term $Y=i_P^G r_P^G X$. For irreducible
admissible $X$, the theorem rules out `SplitsBlock e U` and gives
$X\simeq(\rho\boxtimes\sigma)\circ e$ with $\sigma$ irreducible admissible.

## Proof

Transport $Y$ along $e^{-1}$. By `cuspidal_embedding_prod` in
[AubertLeviSlice](AubertLeviSlice.md), $\rho$ embeds in $Y\circ j$.
For closed $U$ with conjugation modulus trivial on $U$,
`inducingRepresentation_jacquet_eq` cancels the half-modulus of induction
against the inverse half-modulus of the Jacquet action. Thus $Y$ is smooth
induction from the ordinary $P$-action on $X_U$. In this function model,
`term_subquotient` in [AubertLeviEvaluation](AubertLeviEvaluation.md)
rules out a split block and exhibits $\rho$ as a subquotient of $X\circ j$.
Apply the embedding result again, now to the admissible input $X$.

In product coordinates, `factor_of_embedding` uses the range $S\simeq\rho$
of this embedding as the first factor in the construction of
[`TwoFactorExistenceProof`](../../Representation/Smooth/Factorization/TwoFactorExistenceProof.md).
The group $H$ acts on $\sigma=\operatorname{Hom}_A(S,X)$ by postcomposition.
Evaluation at $s\ne 0$ is injective by irreducibility of $S$. For an open
subgroup $K$ of $A$ fixing $s$ and an open subgroup $L$ of $H$, it takes
$\sigma^L$ into $X^{K\times L}$. This gives the dimension bound in
`isAdmissible_multRep`. The same injection transfers smoothness from $X$.

Admissibility and irreducibility of $S$ give scalar endomorphisms by Schur's
lemma. This supplies the hypothesis of `eval_injective` for the map
$S\otimes\sigma\to X$ sending $s\otimes f$ to $f(s)$. The inclusion
$S\hookrightarrow X$ makes this map nonzero, hence surjective by
irreducibility of $X$. The multiplicity space is irreducible by
`isIrreducible_multRep`. Invert tensor evaluation, replace $S$ by $\rho$
and pull back along $e$ to obtain the required equivalence.

## Relation to AGIKMS

In Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3, Definition
C.2.1 (p. 167) selects the GL factor in a Jacquet module. Lemma C.2.3
(pp. 168–169) relates derivatives under Aubert duality, and the proof of
Lemma 7.2.3 (p. 125) starts with a negatively twisted GL factor. The result
here isolates the support calculation for one summand of the Aubert operator
on the Levi. The alternating sum, the conjugate contragredient in the
derivative identity and the restrictions on exponents are outside its scope.

The retained PDF has literature ID `agikms-2410-13504-v3-pdf` and SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
