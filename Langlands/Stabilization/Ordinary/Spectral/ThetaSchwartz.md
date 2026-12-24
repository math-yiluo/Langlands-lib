# Rapid decrease in compact theta and stable subtraction

In Arthur, *A stable trace formula III*, §4, proof of Lemma 4.3,
pp. 56–58, the unnumbered formula on p. 57 writes the correction as
${}^c\varepsilon_M-({}^c\theta_M^E-{}^c\theta_M)$. For the decay of
the theta terms we use Mœglin–Waldspurger, *Stabilisation de la formule
des traces tordue*, vol. 2. In VIII.1.7(1),(3), p. 951, the slice uses
the indicator of one height and the coefficients must decrease rapidly
for each tempered $\omega$-representation. The Schwartz assertions
are VIII.1.8(1), p. 952, for ordinary compact theta, VIII.2.4, opening
paragraph on p. 960, for stable theta, and VIII.3.1(4), p. 962, for
the first endoscopic map.

Let $O$ be an orbital chart with height group $H$, let
$e:\Lambda\simeq H$ be an additive equivalence from a lattice, and
let $\chi$ be a set of linear functionals on compact orbital classes.
`heightClasses` consists of almost compact classes $q$ such that
$$
   x\mapsto T(q_{e(x)})
$$
is rapidly decreasing for every $T\in\chi$. The Library tests this
by bounding $|l(x)|^k |T(q_{e(x)})|$ for each real linear form $l$
and natural number $k$. The triangle inequality
and homogeneity of the norm make this a complex submodule. When $e$
is the identity this is `IsSchwartzClass`. Compact classes belong to
the submodule because a compact representative meets finitely many
heights. Here local constancy lets us give $H$ the discrete topology.
For a full lattice and Haar probability, `weighted_mem_heightClasses`
uses `rapid_weightedFourier` on each coefficient sequence.

The recursion lemmas apply to any submodule of the target. The
compact recursion is VIII.1.5(1), p. 946, evaluated on representatives,
$$
 {}^c\theta_M^G(f)=\phi_M^G(f)-
   \sum_{M\subseteq L\subsetneq G}{}^c\theta_M^L({}^c\phi_L^G(f)).
$$
For
`compactTheta_mem` induction on the Levi order bounds the range by the
submodule containing the ranges of the input maps $\phi_i$. In each
step, the representative gives an input for $\phi_i$ and all the
smaller terms lie in the same submodule. The stable recursion in
VIII.2.2(1), p. 957, subtracts the proper terms
$\sum_{s\ne 1}i_M(G,G'(s))\,{}^cS\theta_M^{G'(s)}(f^{G'(s)})$
from the projected ordinary value. For `subtract_mem`, induction on
dimension gives the corresponding assertion after this subtraction.
`stable_mem` composes with the lift of a stable class.

In VIII.3.1(1),(2), p. 961, the first endoscopic map sums the
transferred stable values with weights $i_{M'}(G,G'(s))$. In the
principal case adding the proper terms back gives the projected
ordinary value. `theta_mem` and `principal_mem` give closure under
these operations. Both recursions use `Coefficient.iLevi` with the
ambient datum first and the Levi datum second. For elliptic ambient
data this is the barred centre order for the Levi datum divided by
that for the ambient datum, cast from $\mathbb Q$ to $\mathbb C$.
The coefficient is zero for nonelliptic ambient data.

For a fixed linear map $p$ to the almost compact quotient, assume the
`IsWeightedFourier` condition on the coefficients of $p(\phi_i(f))$.
`compactTheta_height` uses the inverse image of `heightClasses` under
$p$. `stableTheta_height` and `endoscopicTheta_height` then apply
the subtraction and transfer lemmas with this common projected target.
The estimates hold for the indicated recursive maps. Descent and the
identification of a given weighted character with the Fourier input
are separate questions.
