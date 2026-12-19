# Length-additive products on GL Weyl quotients

Take a standard block shape $B$ and apply the block permutations $\sigma$
then $\tau$. Assume
$\ell(\tau\sigma)=\ell(\tau)+\ell(\sigma)$ for the inversion counts on
blocks. The second lift uses the permuted shape $\sigma B$. `weylMul`
implements the product of lifts with discrepancy $1$, by
`weylRepresentative_mul_of_length_additive`. In particular the signs in the
matrix lifts are included in $w_{\tau\sigma}=w_\tau w_\sigma$.

## Quotient measures

Let $\mu$ be a σ-finite Borel measure on the field invariant under additive
translations and negation. Write $Q_\sigma,Q_\tau,Q_{\tau\sigma}$ for the
three Weyl quotients and $\xi_\sigma,\xi_\tau,\xi_{\tau\sigma}$ for their
`weylMeasure` obtained from $\mu$. Write $s_\alpha$ for `weylSection`.
`exists_weylProductCoordinates` shows that the matrix in

$$
  (x,y)\longmapsto
  [w_\tau s_\sigma(x) w_\tau^{-1} s_\tau(y)]
$$

belongs to the final radical and that the map takes
$\xi_\sigma\otimes\xi_\tau$ to $\xi_{\tau\sigma}$.

Apply `NormalizedIntertwining.exists_inversionProduct` to the block
permutations. It gives a measure-preserving map $c$ on the inversion
entries and a matrix identity for every input pair. Let $r$ apply the two
inverse `weylChart` maps. The identity identifies the displayed matrix
with the inversion radical at $c(r(x,y))$, giving the required membership.
Projecting proves that the displayed map is
$\mathrm{weylChart}_{\tau\sigma}\circ c\circ r$. The inverse charts preserve
measure and the two quotient measures are σ-finite. The product and
composition rules for measure-preserving maps give the claim.

## Operators

`LiftProduct.Composes` quantifies over three intertwining operators satisfying
the corresponding Weyl integral formulas. It requires both the typed
operator identity after alignment of the target actions and equality of
all section values at all group elements. `LiftProduct.composes_of_one`
deduces these from `LiftProduct.eq_comp` and `map_align_eval` when the
discrepancy is $1$, the source Levi is closed, the inducing representation
is smooth, and the measures satisfy the product and s-finiteness hypotheses.

`BlockModels.weyl_comp` applies this result to the three specified GL
measures for every smooth inducing representation on the source block
Levi. Closedness follows from `BlockShape.isClosed_leviSubgroup`. Thus on
the common domain of the integral formulas,

$$
  (J_{\tau\sigma} f)(g)=(J_\tau(J_\sigma f))(g).
$$

This comparison keeps the original inducing carrier throughout. It does
not prove convergence or continuation of the operators. It derives the
GL product step for the integrals of Atobe, Gan, Ichino, Kaletha, Mínguez
and Shin, *Local intertwining relations and co-tempered A-packets of
classical groups*, arXiv:2410.13504v3, §1.7 p. 24 and §2.3 pp. 41–42,
using the Library's signed lifts and inversion-coordinate measure.
