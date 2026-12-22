# The unipotent return formula from orbital integrals

`UnipotentTestReturnStatement` is a sufficient criterion for the return
of the elliptic coefficient from $S$ to $V$ on the entire unipotent range.
It combines the product and measure normalization of Arthur, *A stable
trace formula. I. General expansions*, (1.4), pp. 18–19, and §2,
(2.6)–(2.8), pp. 29–33, with the raw relation at the unipotent terms
on p. 33. The criterion is a derived implication.

Use an enlargement `X`, the Weyl orders `W`, the original identity part
$p$ and `X.IdentityParts p` from `UnipotentContraction`. In particular,
elliptic products over unipotent labels must be unipotent, and induction
into $p$ must come from a unipotent label. Require `EllipticInputs` at the
enlarged level for the ambient group and each proper Levi.

Take finite families of rational orbital measures indexed by $x$ at $V$
and $y$ at $S$, the latter separately for each Levi $M$ including $G$.
Write $O_x,O_y^M$ for their integrals and $a_x,b_y^M$ for their raw
coefficients. Assume on all tests that the elliptic vector at the chosen
identity part is $\sum_x a_x O_x$ at $V$ for $G$, and $\sum_y b_y^M O_y^M$
at $S$ for each $M$. Assume the raw relation
$$
a_x=\sum_M \frac{|W_0^M|}{|W_0^G|}\sum_y b_y^M\rho_y^M I^M(y,x),
$$
where $\rho_y^M$ is the raw unit integral and $I^M$ the induction matrix.
The full-group term is written separately with weight one.

For each $y$ write $e_y,k_y$ for the original orbital label and the added
class of the enlarged lift, and set
$$
D_y^M(f)=\rho_y^M\sum_x I^M(y,x)O_x(f).
$$
Assume the following individual comparisons.

* For $M=G$ the original label is unipotent and for every $f$ one has
  $D_y^G(f)=O_y^G(f\otimes u)$ with the given unramified unit $u$.
* For a proper Levi the induction of $e_y$ vanishes off $p$. Some added
  test $t$ has $\sigma_{k_y}(t)\ne 0$ for the normalized orbital integral
  and, for all $f$ with any corresponding constant term $g$, satisfies
  $D_y^M(f)\sigma_{k_y}(t)=R_M(k_y)O_y^M(g\otimes t)$ with the specified
  weighted integral $R_M$.

Then `X.UnipotentFormulaAt W γ` holds for every unipotent $\gamma$.
In particular the relevant rows have finite support and their Weyl-weighted
sum, using adjoint restriction for the proper Levis, is the elliptic
coefficient at $V$. No finite place in $V$ is required in this deduction.
The raw expansion and the measure and support hypotheses remain necessary
inputs to this argument.
