# The reduced Whittaker weight and leading germs on the split ray

`Langlands.Endoscopy.Outer.pinnedPhase` proves
[`PinnedPhaseStatement`](PinnedPhaseStatement.md) from the factor evaluations
in `WhittakerFactors.Pinned` and the laws and split formulas for the three
orbital families.

## The weight

The epsilon factor is one because $e(a+b)=e(a)e(b)$ and the quotient is
in $\mathbb C^\times$. The splitting factor is eventually one by hypothesis.
The root factor is eventually a product of values of trivial characters,
so it too is eventually one. For the pairing, pull the neighborhood on which
$\chi(x)=\chi(1)$ back along the sequence $z_k\to 1$. Thus for all sufficiently
large $k$ the pairing equals $\chi(z_k)=\chi(1)=1$. On the common tail all
four factors are one, so both formulas in `WhittakerFactors.weight` give one.

## The split germ

Consider any one family with a split formula of weight $w_n$ eventually
equal to one. Choose a separating test $f$ from `Germs.Laws`. Its regular
integral $M(f)$ is nonzero and all the other nilpotent integrals $M_j(f)$
vanish. First fix a depth $k$ at which the expansion for $f$ holds throughout
`small k`. Then choose $n$ so that $t_n=\mathrm{ray}(\mathrm{split},n)$
belongs to `small k`, the split formula holds for $f$, and $w_n=1$.
Each condition holds eventually in $n$ with this fixed $k$.

Write $a$ for the leading germ. Homogeneity gives
$a(t_n)=a(\mathrm{split})$. The full sum in the expansion and the sum over
the subset in the split formula both vanish on $f$. Comparing the two
expressions for the same orbital value gives
$$
a(\mathrm{split})M(f)=I_{t_n}(f)=1\cdot M(f).
$$
Right cancellation gives $a(\mathrm{split})=1$. Apply this argument to $A$
with the weight computed above and independently to $B$ and $C$ with the
constant weight one.
