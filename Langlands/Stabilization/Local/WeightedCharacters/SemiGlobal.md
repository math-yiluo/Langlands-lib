# Semi-global splitting of invariant weighted characters

`SemiGlobalStatement` states the passage from non-invariant to invariant
splitting in Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, X.4.6, pp. 1197–1198. It includes the change of split
component for a single place in (2) and the finite-place-set formula at
the top of p. 1198. The calculation extends the descent argument of
X.4.2, pp. 1184–1186, to two different sets of Levi indices.

## Spaces and coefficients

Fix the bottom Levi $M$, a tensor product representation and the spectral
parameter. The global interval of Levi spaces is `Γ`, the places are `ι`,
and each place has its own interval `Λ v`. A tuple $l=(L_v)_v$ belongs
to the product of these intervals. In the Euclidean direct sum of the
local split components at $M_v$, use the following relative spaces in
`PlaceSpaces`.

* `U` is the orthogonal complement of the diagonal $\mathfrak a_M$.
* `V l` is the direct sum of the $\mathfrak a_{M_v}^{L_v}$.
* `G g` is the orthogonal complement of the diagonal $\mathfrak a_g$.

The input `lift l` specifies the global Levi whose relative space is
$U+V_l$. Both the local spaces and the lift respect inclusion. The
coefficient `d g l` vanishes unless the lift is $g$ and otherwise is
`GMFamily.measureFactor` for $U\oplus V_l\to G_g$. This is the
Euclidean normalization of the coefficient of X.4.6. `above k g l`
uses the relative spaces perpendicular to $V_k$ for the second
splitting. The first conclusion gives the product of the two factors,
including the zero cases.

## Recursions

`C` represents the semi-global Levi maps of X.4.6(1) from VI.1.6–1.7,
and `L v` the corresponding local maps. As in `CompactComparison`, the
ordinary recursion is `CompactSystem.Recursion` on the almost compact
spaces. This uses the maps on the test domains on which all evaluations
are defined. `Terms` gives the constant terms on tests and orbital
classes with values in algebraic tensors. This models factorizable
inputs and finite linear combinations. No completed tensor product
assertion is made.

`Splitting` is the constant term identity for the global Levi maps in
the calculation passing from $J$ to $I$. Only the intermediate global
Levi `lift k` can contribute to a fixed local tuple $k$. The identity
expands this constant term as a sum of tensors of local Levi maps on
constant terms, with coefficient `above`. Assuming this map identity,
`onTests` and `onClasses` satisfy the global recursion whenever the local
rows satisfy the local recursions. `evaluate` extends the product of
local linear evaluations by the universal property of the tensor product.

## Height integral

At global height $X$, take `Y` to be the fibre `SemiGlobal.fibre p X`
or coordinates on it, with the measure $\mu$ of the splitting formula.
Here $p_v$ projects heights to the global split component and the fibre
condition is $\sum_v p_v(X_v)=X$. The local rows at `y` use the
corresponding $X_v$. The statement allows real and counting measures.
The non-invariant splitting after Fourier transformation is an input,
as is integrability of the terms with nonzero weight. At one place the
Fourier step is restriction in the transverse twists as in `FibreFourier`.

For every global class the invariant character has the same expansion
with the local invariant rows. If the constant terms are pure tensors
with components $f_{l,v}$ on the contributing tuples, this becomes

$$
 I_M^g(\pi_V,\lambda,X,f)=
 \sum_l d(g,l)\int_Y \prod_v I_{M_v}^{L_v}(\pi_v,\lambda,X_v,f_{l,v})\,d\mu.
$$

In particular at one place the product has one factor and the fibre is
$p_v(Y)=X$. The local and global intervals and split components may
still differ.
