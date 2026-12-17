# Extremal coefficients for standard induction

Let $Z$ be the compact grading point, $z$ the bottom value from the root
geometry, and $s$ the trace of $\operatorname{ad}(Z)$ on the compact part
of the nilradical. `HasRootGeometry.compactTrace` defines $s$ through a
compact Levi lift. Injectivity gives independence of the lift. In a real
adjoint eigenbasis `compactTrace_re` computes its real part as the sum of
the positive grades with multiplicities.

Suppose $W$ satisfies `HasGradingScalar` and $V$ is a determinant twist as
in standard induction. The theorem `coefficientScalar` gives the scalar
$z+s$ after evaluation at one on the coinduced module of $V$. The proof
uses the determinant differential on the lift of $Z$. Its full nilradical
trace splits into $s$ and the transfer trace by `nilradical_trace_split`.
The latter combines with the scalar on $W$ to give $z$. The defining
equivariance of coinduction transfers the calculation to evaluation.

For a `BottomTest` with embedding $f$ and projection $p$, consider a linear
map $F$ from its compact type to this coinduced space with
$ZF(x)=F(Zx)+cF(x)$, the condition `IsGradingShift`. If
$\operatorname{Re}c\leq\operatorname{Re}s$, `apply_eq` gives

$$F(v)=\mathrm{constants}\big(e(F(f(p(v))))\big),$$

where $e$ denotes evaluation at one. Indeed the lower grading spectrum
maps to zero by `VoganCoinducedGrading`. On the upper eigenspace the same
module gives recovery from evaluation. For strict inequality even the
upper eigenspace maps to zero by `zero_of_lt`. These are the bounds for
maps obtained by fixing a homogeneous exterior argument in a grading
equivariant cochain.
