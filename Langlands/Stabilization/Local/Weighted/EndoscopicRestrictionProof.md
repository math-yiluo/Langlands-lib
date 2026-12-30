# Restriction of the endoscopic coefficient to a class subsystem

`endoscopicRestrictionLaws` proves `EndoscopicRestrictionLaws`. Write $R$ for the
original row, $T$ for its restriction to the class $J$, and $L$ for
`EndoscopicRestriction.map`. This map includes the logarithmic germs and
projects the ordinary induction quotient. Given `EndoscopicRestriction` data
and `StableComparison` at a stable input $\delta$, the formula is

$$
  \rho^{G,\mathcal E}_J(\delta) = L\bigl(\rho^{G_J,\mathcal E}_J(\delta)\bigr).
$$

The source is Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, III.1.4(i) and the nonmaximal step of (ii), printed
pp. 318–320 (PDF pp. 345–347), `moeglin-waldspurger-2016-twisted-stabilization-1`,
PDF SHA-256 `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`.
The source treats the unipotent fibre. Here the two rows use the same given
Levi transfer and auxiliary coordinates. The theorem concerns the ordinary
nonexceptional sum `rhoEndoscopicJ`. The rows supply the stable lifts and
transfer squares, and the restriction data supply the projection on
contributing pairs and the root and centre comparisons.

## Primed classes and weights

A slot $i$ consists of an elliptic parameter and a primed lattice above $J$.
Write $j=\pi(i)$ for `D.project i`. Both primed lattices map to $J$ under
integral pullback. Injectivity on submodules identifies them (`primed`). By
`EndoscopicRow.above_card` each set of classes above $J$ contains at most one
element. Each contains its indicated lattice, so the two sets agree
(`classes_eq`, corresponding to (2) on p. 319 for contributing pairs).

Put $k=[Z_J:Z]$ and $d_i=[Q_j:P_i]^{-1}$, the scalar `D.factor i`. Since the
parameters are elliptic, the matrix weights $w_R(i)$ and $w_T(j)$ have a
common Levi numerator. Their denominators are $[P_i:Z]$ and $[Q_j:Z_J]$
by `upper` and `lower`. In `weights`, multiplicativity gives

$$
 [P_i:Z][Q_j:P_i]=[Q_j:Z]=[Z_J:Z][Q_j:Z_J],
 \qquad w_R(i)d_i=k^{-1}w_T(j).
$$

## Transfer of a single term

By `subsystem`, which supplies the root comparison of (3) on p. 319,
each tuple of restricted primed roots is a tuple of the original primed
roots. As the lattices and ranks agree, inclusion of the generating sets
gives inclusion of logarithmic spans (`logs_le`). Tensor this inclusion
with the projections of the primed stable and ordinary induction quotients
to obtain maps $f$ and $g$, respectively. The stable annihilator is the
inverse image of the ordinary one, so `smallerAnn` suffices for both maps.

Let $e_R,e_T$ be the inclusions `stableCoefficient`, and $t_R,t_T$ the maps
`transferTerm`. The proof of `transfer` establishes both squares

$$
 e_R f = g e_T, \qquad t_R f = L t_T.
$$

Indeed, on a pure tensor choose a stable representative of the quotient
class. The first square forgets stability and takes the class of the same
representative on either path. The second uses the same germ pullback and
Levi transfer on either path. Tensor induction then gives both equalities
on every tensor.

Write $s_R(i),s_T(j)$ for `stableTerm` at $\delta$. The assumption
`StableComparison` says $e_R(s_R(i))=d_i\,g(e_T(s_T(j)))$.
By `stableInclusion_injective` and flatness over $\mathbb C$, $e_R$ is
injective. The first square thus gives $s_R(i)=d_i f(s_T(j))$. Applying
$t_R$ and using the second square gives the termwise transfer formula
$t_R(s_R(i))=d_i L(t_T(s_T(j)))$.

## Summation and ordinary comparison

`total` writes each double sum as a sum over slots. In `regroup`, group
the original slots by $\pi$. By the fibre count in `stableRestrictionLaws`
applied to `D.fibres`, exactly $k$ slots lie over $j$. The weight and
transfer formulas make every weighted term in that fibre equal to
$k^{-1} L(w_T(j)t_T(s_T(j)))$. Since `D.finite` gives $k\ne 0$, summing
cancels the reciprocal index. Summing over $j$ proves the restriction
formula.

Finally `ordinary` compares the ordinary coefficient maps on the original
orbital basis. `SameWeights` supplies a matching subsystem basis vector
with equal weights on the root bases spanning $J$. By `basesIn_restrict`
the class sums use precisely the same root bases. Their germs agree, and
projection takes the quotient class of the matched vector to its original
class. Thus $L\circ U.\mathrm{rho}(J)=O.\mathrm{rho}(J)$ for the subsystem
and original weights $U,O$. Evaluating at the transferred distribution
`X.fibre δ` gives the ordinary comparison for $R$ whenever it holds for
$T$. This is the implication used for nonmaximal classes on p. 320. The
separation argument for the maximal class lies outside this theorem.
