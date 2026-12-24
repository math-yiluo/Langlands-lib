# Cuspidality by descent of the geometric defect

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VIII.4.4, p. 977, conclude the geometric construction by testing on
distributions induced from a proper Levi. `EpsilonCuspidalStatement` is
this step for any map satisfying `Epsilon.Realizes`, in particular the
map of `EpsilonMapStatement` under its hypotheses.

Fix $R$ properly contained in $M$. The spaces $\mathfrak a_G$,
$\mathfrak a_M$, $\mathfrak a_R$ and $\mathfrak a_L$ are subspaces of a
common real inner product space. Properness is expressed by the strict
inclusion $\mathfrak a_M < \mathfrak a_R$. In `ProperDescent`, `c` is the
compact constant term from $M$ to $R$, so `c.dualMap` is induction on
distributions. The maps `f l` take the ambient constant terms. The ordinary
descent formula of II.1.7 is explicit in `ordinary`, with `descentD` as
coefficient. `comparison` is the induction hypothesis on the ambient Levis
with $\mathfrak a_L\ne\mathfrak a_G$.

The endoscopic calculation uses `Weighted.EndoscopicInductionLaws` of
II.1.15(1). `E` and `D` are the weighted transfer families for $R$ and
$M$. The spaces `U` and `V` specify the allowed distributions. The inputs
are the span and kernel conditions, compatibility of transfer with the
constant terms, preservation of the allowed subspaces by dual constant
terms, the individual endoscopic descent formulas, and the identification
of the endoscopic integral on the transfer image. The geometry of the
nonzero coefficients is supplied by `Weighted.DescentGeometryLaws`.

Assume induction preserves geometric distributions. Fix an extension
$\rho$ of the height pairing on $M$ and an almost compact constant term
$C$ adjoint to induction on regular evaluations. The conclusion is equality
of the two weighted forms on every induced geometric distribution, hence
annihilation of the defect class by these distributions. Orbital separation
on $R$ then gives $C\circ\epsilon=0$. Taking this assertion for each proper
$R$ gives the constant term criterion for cuspidality.
