# A labelled cutoff identity for the rank-two discrete spectrum

`KPRankTwoLabelledCutoffStatement` is an analytic input for the discrete
trace comparison. It adapts the cutoff method of `KPRankTwoSignedComparison`
to a comparison starting with a genuine discrete constituent. Here the
covering test at infinity comes from a square on a central label space.
The underlying model for comparing truncated traces is Y. Z. Flicker,
*Automorphic forms on covering groups of GL(2)* (1980), §§4.1–4.3.
The precise operator conditions and convergence below are internal.

## Tests and operators

Take the rank-two cover data with determinant twist zero over a number
field with compact additive adelic quotient. Fix a genuine discrete summand
with its central character, a nonzero finite invariant quotient measure and
a Lie group model of the pure archimedean subgroup. Beyond one finite set,
take any finite enlargement $V$ with tame complement fixing the summand
as in `tameFixed`. Use arbitrary outside Haar measures and an orthogonal
irreducible decomposition of the covering discrete spectrum containing the
summand. Require central labels as in `TraceCentralLabels`.

Restrict to the prescribed central character. On each label $a$, the test
$Z(a,s,k)$ extends the product of the anti-genuine finite tests $k$ at $V$,
the square $A_s^*A_s$ for a manifold test $s$ at infinity and the outside
fixed-space projection. Use compatible local splitting topologies, Haar
measures and the norm and continuity data of the statement, assuming trace
class for all these $Z$. Choose continuous ring identifications between the
finite completion models with continuous inverses. For projected Haar
ratios $r_v>0$, let $T(f)$ be the ordinary product test at $V$ and put
$$
 U(f)=\frac{\prod_{v\in V} r_v}{\operatorname{kpInfinitePowerScale}(K,2,n)}T(f).
$$
Require an orthogonal irreducible decomposition of the entire ordinary
discrete spectrum and bounded operators $L(a,s)$ on the canonical Hilbert
space, fixed outside $V$ in the sense of `OutsideFixed` and commuting with
the local actions at $V$. The discrete compression of $T(f)L(a,s)$ must
be trace class for every $f$.

## Truncation and normalization

For each $a,s,k$ and **every** componentwise orbital match $f$, take
measurable cutoffs on both quotients with omitted measures tending to zero
and heights $y_i\to+\infty$. Write $G_i(l)$ for the trace of the cutoff
applied after the covering word and $Z(a,s,k)$, multiplied by `tameScale`.
Write $O_i(l)$ for `ordinaryCutoffTrace` of the ordinary word applied after
$U(f)L(a,s)$. Require two corrections $M,N$ satisfying `LineAsymptotic`
at these heights. Each thus has a constant term given by one `LineTrace`
after subtraction of a linear term. For each word $l$ there must be $c_l$
with
$$
 G_i(l)+M_i(l)-O_i(l)-N_i(l)-y_i c_l\longrightarrow 0.
$$
The cutoffs and heights work simultaneously for all words.

Take an outside-spherical ordinary summand $P$ with compression weight of
positive real part for some $U(f)L(a,s)$ on a matched pair. For any
irreducible admissible local representations occurring in $P$ and any tuple
$f^0$ of local tests of trace one on them, require the weight of
$T(f^0)L(a,s)$ to vanish off one label $b$ and to equal $uQ(s)$ at $b$,
with $|u|=1$ and `KPManifoldTraceFactor` for $Q$. This normalization applies
to contributing residual summands as well as cuspidal ones. No local
character lifts are part of the input. This file states the comparison.
