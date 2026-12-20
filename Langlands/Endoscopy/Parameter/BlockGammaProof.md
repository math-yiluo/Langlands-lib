# The monodromy factor in block coordinates

`Langlands.Endoscopy.Parameter.blockGamma` proves `BlockGammaStatement` from
[`BlockGamma`](BlockGamma.md). It computes the part of the modified gamma factor
that remains after separating the epsilon value of the underlying Weil
representation. The formula corresponds to the product over $\mu\in X(\phi_d)$
in Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, *Local intertwining relations and
co-tempered A-packets of classical groups*, arXiv:2410.13504v3, Appendix A.1
(`agikms-2410-13504-v3`, `2410.13504.tex`, lines 10224–10274). The proof derives
the product from the matrix identities in the hypotheses. It handles the full
family simultaneously and requires no separate multiplicativity hypothesis.

## Monodromy and Frobenius

The representation `artinFactorPair` is the dual of `geometricPair`. In `split`,
a covector is pulled back along $g^{-1}$, evaluated on the lifted coordinate
basis and regrouped by the supplied bijection $e$. For each block of dimension
$h d$, this gives $d$ covectors of dimension $h$. The identity `split_act`
computes the action of the dual of an intertwined matrix by a sum within the
corresponding block.

For the upper root with parameter $u$, the symmetric power entry in row $i$
and column $j$ is $\binom{j}{i}u^{j-i}$ for $i\le j$ and zero otherwise.
`step_deriv` uses the binomial calculation of `SpecialDeligne` to find its
derivative at zero. It equals $j$ when $j=i+1$ and zero elsewhere.
`intertwine_N` differentiates the given intertwining identity entrywise.
The negative transpose on covectors therefore sends the coordinate at $j-1$
to the coordinate at $j$ with coefficient $-j$. Since each such coefficient
is nonzero, `kernel_iff` says exactly that the first $d-1$ covectors vanish.
For each $\tau$ itself, triviality on the Deligne factor makes the derivative
zero (`trivial_N`).

`split_weil` evaluates the geometric norm diagonal at the inverse Weil element,
as required by the dual action. Its first entry is the half Artin norm of the
original element. The twist is evaluated at the inverse, so its power is $-c$.
On inertia the half norm is one. On the specified geometric Frobenius it is
$R=\sqrt q$, where $q$ is the residue cardinality. By `arthurEntry_diagonal`,
the operator on the $j$th covector is then

$$
  W_j A,\qquad W_j=R^{-c} R^{d-1-j} R^{-j},\qquad 0\le j<d,
$$

where $A$ is the Frobenius operator of `artinFactorPair` for $\tau$.
`decompose` restricts the coordinate equivalence to inertia invariants.
There the operators $A$ are exactly those whose characteristic-polynomial
roots define `weilSpectrum`.

## Determinants

`kernel_det` projects the kernel to the last coordinate in each block.
`quotient_det` projects the fixed space onto all the earlier coordinates.
This second projection is surjective and has the monodromy kernel as its
kernel, so the first isomorphism theorem identifies the quotient with the
product of these coordinates. For both projections `det_coord` uses
`Correspondence.AssemblyDeterminant.det_piMap_fin` to factor the determinant.

Put $T=\exp(-s\log q)$ and let $z$ range over the roots of the characteristic
polynomial of $A$, with multiplicity. `det_scaled` and `det_euler` compute the
determinants of $tA$ and $1-tA$ from these roots. The latter calculation uses
the characteristic polynomial at $t^{-1}$ for $t\ne 0$ and treats $t=0$
directly. No diagonalization is needed.

On the quotient, reversing the indices $0,\ldots,d-2$ pairs the powers
$R^{d-2-j}$ with $R^{-j}$ in the product. `weight_prod` therefore gives
$\prod_{j<d-1}(-T W_j z)=(-R T z R^{-c})^{d-1}$, also valid for the empty
product when $d=1$. On the kernel the weight is $R^{-c}/R^{d-1}$. Shifting
$s$ to $1+s$ replaces $T$ by $T/R^2$ (`point_shift`). With $z'=z R^{-c}$,
`block_det` obtains

$$
 (-R T z')^{d-1}\frac{1-z'T/R^{d-1}}{1-z'T/R^{d+1}}.
$$

`monodromy_det` rewrites `arthurGamma` using `quotientValue_det` and the two
Euler denominators. Distributing multiplication and division over the block
products now yields `blockTerm` for every root. No Euler denominator is
cancelled, so the identity holds at every $s$ with Lean's total division.
