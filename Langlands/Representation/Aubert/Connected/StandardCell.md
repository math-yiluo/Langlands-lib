# The open cell for standard induction

`Langlands.Aubert.General.RationalPointFamily.Connected.rationalStandardCellUnit`
works on the smooth complex representations of the literal Levi $M_K$ of a
standard parabolic $P_K=M_K U_K$ in the rational points of a connected reductive
group over a nonarchimedean local field. A standard cocharacter $\zeta$ for $K$
specifies the opposite parabolic $Q=M_K N$. The natural transformation has
components

$$A\longrightarrow r_Q(i_{P_K}A).$$

It is the specialization of `oppositeCellUnit` with `Measure.haar` on $N$.
At a compact open level $L$ with $L\subseteq P_K(L\cap N)$ and a vector $t$
fixed under the inducing action of $L\cap P_K$, the formula of
`oppositeCellUnit_app_apply` takes the class of the section supported on $P_K L$
with value $t$ at the identity and divides by the volume of $L\cap N$.
The name refers to the prescribed candidate for the unit of second adjointness.
This construction alone asserts naturality.

## Derivation

This is an internal application of `General.OppositeCellUnit` in the direction
complementary to `General.RationalOppositeCellUnit`. The latter constructs the
map $A\to r_{P_K}(i_Q A)$ using Haar measure on $U_K$. For the adjunction
conventions see D. Renard, *Représentations des groupes réductifs p-adiques*,
9 July 2026, VI.9.6, printed p. 202 (PDF p. 208, equation (VI.9.6.3),
`renard-2026-representations-groupes-reductifs-padiques`). The choice of a
specific radical volume here belongs to the open-cell construction.

`rationalStandardCell_hypotheses` uses continuity of the standard projection.
The cocharacter description of the standard parabolic and the dynamic
opposite-radical intersection theorem give $P_K\cap N=1$. The lower factorization
in `rationalOppositeIwahoriBasisStatement` produces the required cofinal levels.
By `rationalOppositeHaarReciprocity` the half character on $P_K$ restricts on
$M_K$ to the inverse half character for $N$. Squaring this inverse half
character and multiplying by the full character of $N$ gives one, as required
for equivariance of the normalized classes.
