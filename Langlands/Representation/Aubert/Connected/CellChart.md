# Open-cell units in Levi coordinates

`Langlands.Aubert.General.CellChart G B` packages two semidirect decompositions
$P=M N$ and $Q=M U$ in a locally compact nonarchimedean group $G$, and a
multiplicative homeomorphism $b\colon B\simeq M$. The radicals are closed.
Further fields give the hypotheses of `oppositeCellUnit` for induction from $P$
and Jacquet restriction along $U$. They specify continuity of the projection
$P\to M$, triviality of $P\cap U$, cofinality of compact open $K$ with
$K\subseteq P(K\cap U)$, and the identity on $M$ for the product of the
inverse half character for $U$, the half character for $N$ and the full
modulus for $U$.

## Maps

`ind` and `res` abbreviate `FaceStage.coarseInduction` for $P$ and
`FaceStage.coarseJacquet` for $Q$. Write $T$ for pullback along $b^{-1}$ and
$S$ for pullback along $b$. `subgroupUnit` uses the chosen `Measure.haar` on
$U$. `unit` transports it to $B$ by first mapping $A$ to $S T A$, then
applying $S$ to the subgroup map on $T A$. `inChart` composes a subgroup
adjunction with the pullback equivalence. The composition formula for units
proves `inChart_unit` whenever the given adjunction has unit `subgroupUnit`.

## Recognizing a representative

For $K$ compact open, `volume K` is the complex scalar given by the Haar volume
of $K\cap U$. It is nonzero by `oppositeCellVolume_ne_zero`. Given an inducing
vector $t\in A$, `IsSection K A t f` requires that the section $f$ take value $t$
on $K$ and vanish outside $P K$. For the factored levels above `unit_apply` gives

$$\eta_A(t)=\operatorname{vol}(K\cap U)^{-1}\,[f].$$

Here `proj` forms the Jacquet class and `proj_map` gives its functoriality.
The proof recovers the fixed-vector condition from constancy at the identity.
Covariance and the prescribed support identify $f$ with `cellFunction`, so the
formula follows from `oppositeCellUnit_app_apply`. `exists_isSection` constructs
such representatives for any $t$ at all sufficiently small compact open levels
using smoothness and continuity of the projection. `value_mul` proves right
$K$-invariance directly by considering points inside and outside $P K$.

This construction and its lemmas are internal consequences of the Library's
`OppositeCellUnit`, `SecondAdjointnessCell`, `FaceTerm` and
`CuspidalRemainderTransport` modules. They provide a criterion using values of
sections that can be applied after transporting coordinates or inducing in stages.
