# Recognition of the measured induction matrix on constant terms

`unipotentInductionRow` proves `UnipotentInductionRowStatement`. The proof
uses the same coordinate computation for two distributions on the identity
part. The zero distribution gives linear interpolation. A scaled induced
distribution gives the support criterion and the matrix entries.

## Coordinates of a measured row

Write $e_x$ for the orbital label of the rational lift $P_x$, $r_x$ for
its measure ratio and $O_x$ for its orbital integral. The hypothesis on
hyperspecial levels allows `unipotentClass` to put $e_x$ in the elliptic
unipotent range. The equivalence $U$ of `unipotentLabelEquivalence` sends
$e_x$ to the tagged class of the unipotent factor of $P_x$. By hypothesis
this is $E(x)$, so $x\mapsto e_x$ is the bijection $U^{-1}\circ E$ onto
that range (`label_range`).

Let $p$ be the unique identity part from `unipotentInduction`, and let
$d$ be a distribution in its basis space. Write $c(e)$ for its coordinates
at the unipotent indices. By `mem_Γunip_iff_part` and uniqueness of $p$,
these are exactly the indices of the basis at $p$. The theorem
`unipotentMeasureCoordinates` identifies the equality
$d(f)=\sum_x b_x O_x(f)$ on all tests with equality of coordinates.
At $e_x$ only the summand $b_x r_x$ contributes. At any nonelliptic
unipotent index every summand is zero. Since $r_x$ is a unit,
`coordinates_iff` and `expansion_iff` give the following necessary and
sufficient conditions.
$$
c(e)=0\quad(e\in\Gamma_{\rm unip}\setminus\Gamma_{\rm ell}),
\qquad b_x=c(e_x)/r_x\quad(x\in B).
$$

## Linear interpolation

The ratio identities give a linear map $R:f\mapsto (O_x(f))_{x\in B}$.
Taking $d=0$ above shows that the only row annihilating its image is the
zero row. Every linear form on $\mathbb C^B$ is a row by expansion in the
coordinate vectors (`tuple_row`). Thus the dual map of $R$ is injective.
In `section_of_unique_zero_row`, `LinearMap.dualMap_injective_iff` gives
surjectivity of $R$, and a linear right inverse $L$ interpolates the
prescribed values.

## The scaled source and the common kernel

Fix a unipotent Levi index $\mu$. Semisimple support makes each nonzero
projection of its induction match the part of $\mu$. By
`LeviInduction.MatchesParts.unipotent_iff` this projection lies over $p$.
The sum in `LeviInduction.evaluates` therefore reduces to one term. For
any $z\in\mathbb C$, the distribution $\varphi=z\,I.\mathrm{ind}\Gamma(\mu,p)$
satisfies $\varphi(f)=zD_\mu(g)$ for every constant term $g$ of $f$.
Every $f$ has a constant term, so `row_iff` applies the expansion criterion
with $c(e)=z\,I.\mathrm{res}\Gamma(e,\mu)$. This includes $z=0$.

Under the support condition the resulting expansion vanishes on $\ker R$.
If support fails, no row can express $\varphi$. The identity
$\varphi=\varphi\circ L\circ R$ would give one by expanding $\varphi\circ L$
using `tuple_row`. Hence some $f$ gives $d=f-L(Rf)$ with $\varphi(d)\ne0$.
Since $Rd=0$, `test_of_no_row` yields the single test $\varphi(d)^{-1}d$
in the common kernel. Every constant term of this test has scaled value
one. Existence of a constant term then rules out vanishing on the common
kernel, proving the converse.

## The measured Levi matrix

For each measured Levi lift $Q_y$ with label $\mu_y$ and ratio $s_y$,
its integral on $g$ is $s_yD_{\mu_y}(g)$. Apply `row_iff` with $z=s_y$.
Cancelling the unit $s_y$ shows that $I.\mathrm{res}\Gamma(e,\mu_y)$ must
vanish at every nonelliptic unipotent index $e$. The entries are
$$
a_{yx}=s_y\,I.\mathrm{res}\Gamma(e_x,\mu_y)/r_x.
$$
Conversely the support and these entries give the asserted equality of
integrals row by row. No finiteness of the Levi indexing set is needed.
