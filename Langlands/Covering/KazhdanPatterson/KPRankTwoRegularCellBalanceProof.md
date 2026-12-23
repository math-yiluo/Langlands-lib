# Subtracting the two discrete terms from the regular period balance

`kpRankTwoRegularCellBalance` proves `KPRankTwoRegularCellBalanceStatement`.
The proof combines the two word cutoff formulas with the geometric period
identity for a single split average.

The transported norm-one Haar measure is right invariant and compatible
with the ordinary quotient measure. Discreteness of the rational subgroup
gives a Hausdorff quotient, so the compact translated split cutoffs are
measurable. Each point eventually belongs to the cutoff. By finiteness of
the quotient measure, `cutoff_compl_tendsto` gives the required decay of
the omitted volume.

Apply `kpCoverWordCell` first to get positivity of the Haar scale. The
selected matching hypothesis supplies the transformation law on the
finite covering factors. The same cutoff theorem then gives the operator
$B_1$ and its normalization before choosing any outside Haar measures or
word. Assume the two trace class hypotheses and fix such measures and a
word. Use `kpRankTwoRegularWordPeriodSingleAverage` with scalar $1$ to
obtain the inserted kernels, their orbit balance, the eventual formula for
$B$, and the limit
$$
 O(r)-Mn C(r)-rs \longrightarrow B,
$$
where $O,C$ are the ordinary and covering periods, $M$ is the joint
moment scale and $s=Mc\,2(n-1)p$ in the notation of the statement.

Identify the ordinary source by the regular pullback equation and the
covering kernel by its normalized split formula. `kpOrdinaryWordCell`
with scalar $1$ and the covering cutoff conclusion give
$$
 O(r)-M L_0(r)\longrightarrow c_0d_0,\qquad
 C(r)-L_1(r)\longrightarrow d_1.
$$
`subtract_cell_limits` subtracts the first of these limits from the
geometric limit and adds $Mn$ times the second. Cancellation in the
integrands leaves $M L_0(r)-Mn L_1(r)-rs$ with limit
$B-(c_0d_0-Mn d_1)$. No individual limit of a complementary cell integral
is used.
