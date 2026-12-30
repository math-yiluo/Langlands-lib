# One loop class map from a tame sheet

[`tameSheetLoop`](TameSheetLoopProof.lean) proves
[`TameSheetLoopStatement`](TameSheetLoop.md). Fix the parameter $u_0$,
lift, rotation and field supplied by `HasTameSheet`. Write $Y_\pi$ for
the cocharacter coinvariants of `cocharacterRep R π` and $[n]$ for the
class of $n$ in this group. Lean uses the multiplicative version of $Y_\pi$
for the target of a loop homomorphism.

## Evaluation and the integral boundary

By [`loopRotationFixed`](SheetLoops.md), evaluation through $j_0$ on the
chosen lift gives a homomorphism $\mathrm{ev}$ from loops of $H$ to the
tame torus. Its underlying character is the one in `HasTameSheet`.
Consequently the specified central sections evaluate to `tameCentre`,
and sections reducing to the identity component have tame neutral
character. The central sections meet every reduction component.

With these tests, [`tameIntegralBoundary`](TameIntegralBoundaryProof.md)
gives a homomorphism $\mathrm{val}$ to $Y_\pi$ satisfying `HasIntegralBoundary`.
It also gives `hrep`, the equivalence between $\mathrm{val}(z)=[n]$ and
the assertion that $\mathrm{ev}(z)$ represents the form
$x\mapsto\langle x,n\rangle$ in the sense of `tameRepresents`. This test
uses orders on all characters and leading coefficients on the kernel of
the cyclic sum.

## Compatibility with the neutral fixed model

Write $j$ for the factor of $j_0\circ i$ through the neutral fixed model
and $\mathrm{ev}'$ for evaluation through its inclusion `B.inc` into $K$.
The two paths from $H'$ to $K$ agree. Evaluating on the same lift therefore
gives `hcomp` from `loopRotationFixed`. For every loop $w$ of $H'$, the
underlying characters satisfy

$$
  \mathrm{ev}'(j_*w)=\mathrm{ev}(i_*w).
$$

If $[n]=\mathrm{val}(i_*w)$, rewriting by this identity and
applying `hrep` shows that $\mathrm{ev}'(j_*w)$ represents $n$.

The proof applies [`tameNormLoop`](TameNormLoopProof.md) with the same
$\mathrm{val}$. The period relation for the Weyl element passes to its
weight map by `weylGroupRootRep`. For the column of $n$ at $u_0$ followed
by `B.norm`, `loopRotationFixed` gives the product of the sheet values
$a(g)$ raised to $\langle x,\rho(g)n\rangle$. Their rotation law and the
assumed orders imply that this column norm also represents $n$. Writing $z_n$ for this norm loop,
$z_n^{-1}j_*w$ has tame neutral evaluation and extends to a section by the
sheet extension test. This integral correction leaves the modification class
unchanged in the neutral fixed model. The given degree identity and
injectivity on Picard components along $j$ then give $q(n)=[P]$ for every
modification $P$ with loop $w$ and every such lift $n$.
