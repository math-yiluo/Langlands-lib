# The p-typical projection of ordinary power series

Let $p$ be prime, let $R$ be a commutative ring, and fix a ring map
$a\colon\mathbb Z_p\to R$. Write $E_p$ for the image of the Artin–Hasse
series `Langlands.ArtinHasse.series p` under $a$. Its normalization is
$E_p(X)=1+X+O(X^2)$, as in the discussion of Fontaine, *Groupes p-divisibles
sur les corps locaux*, Chapter II, no. 6.1, pp. 108–109, in `ArtinHasseGhost`.
The projection below is derived from this normalization and the ghost identity.

For $f\in 1+XR[[X]]$, start with $P_0=1$ and define, for $d>0$,

$$
 c_d=[X^d](f-P_{d-1}),\qquad P_d=P_{d-1}E_p(c_d X^d).
$$

`piece` is the last factor (with value one for the dummy index zero),
`approx` is $P_d$, and `coord` gives $c_d$ at positive indices. The
normalization gives `coeff_approx` by induction, since the correction
changes degree $d$ by $c_d$ and leaves smaller degrees unchanged.
`Langlands.ArtinHasse.projection a f` has Witt coordinates $c_{p^i}$ for
$i\ge 0$. The recursion makes sense for arbitrary series and commutes with
coefficient maps (`map_projection`).

For normalized series, `ghost_projection` gives

$$
 [X^{p^n}]\frac{X f'}f=\sum_{i=0}^n p^i c_{p^i}^{p^{n-i}}.
$$

Indeed, one can replace $f$ by $P_{p^n}$ in this calculation. Only factors
indexed by divisors of $p^n$ contribute, and their terms follow from the
logarithmic derivative of $E_p$. In characteristic-zero fields the ghost map
is injective, so the formula gives additivity for multiplication of normalized
series. An embedding into the fraction field proves the same for domains of
characteristic zero. Applying this result over a polynomial ring over
$\mathbb Z_p$ in two families of indeterminates and specializing the
coefficients proves `projection_mul` for every $R$ as above.
