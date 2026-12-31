# Comparing the numerator on a fixed block

`StandardChart.Return.compare_num` compares an arbitrary fraction $J$ continuing
the weak integral with a full compact-picture presentation $p$ on the common
Levi. This is an internal consequence of the fixed-vector construction in
`IntertwiningPicture`, the measure comparison in `IntertwiningMeasure` and
Laurent uniqueness in `IntertwiningLaurent`. As in `IntertwiningBlock`, write
$I,I'$ for the two maps `pack` at the common level. Allow either parabolic to
use a cocharacter different from the representative of the common Levi.

Write $p$ as $P/d$ and $J$ as $N/D$. In the formulas below $P,d$ are evaluated
after lifting the complex twist by $\varphi$. There is a nonzero constant $c$
accounting for the quotient measure. Indeed `measure_transfer` transports
smooth dual functionals through the Levi equivalence and twist. On matching
representatives the scalar integrands agree, so `quotient_scalar` gives the
same scale for all parameters and vectors.

In `transfer_fixed` the equivariant full operator takes level-fixed inputs to
level-fixed outputs. Hence, for each input $v$ and each lifted regular point,
there is a target coordinate $w$ with
\[
 P(z)Iv=d(z)I'w.
\]
On the lifted convergence region, the weak integral at compact arguments has
value $c$ times the section represented by $w$. A linear left inverse of $I'$
recovers $w$ from $d(z)^{-1}P(z)Iv$. Finite dimensionality of the source makes
the resulting linear map $v\mapsto c w$ continuous. This exhibits an integral
operator throughout the open preimage of the convergence region.

By hypothesis that preimage is nonempty. Where also $D(z)\ne0$, uniqueness of
the weak integral gives
\[
 d(z)I'N(z)v=D(z)cP(z)Iv.
\]
The nonvanishing locus of $D$ is open dense, so the equality holds on a
neighborhood of some point. Both sides have finite Laurent expansions by
`expansion_num` and the monomial description of the lift. The equality
therefore holds everywhere. Since $d$ is nonzero at the chosen point, it
is nonzero on an open dense set of imaginary twists. On this set the two
numerators are proportional after packing, with factor $D(z)c/d(z)$.
The comparison does not require that factor to be nonzero.
