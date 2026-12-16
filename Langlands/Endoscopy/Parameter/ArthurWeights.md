# Weights at the simultaneous diagonal

Atobe–Gan–Ichino–Kaletha–Mínguez–Shin,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), §4.1, pp. 80–81,
define $r$ from the irreducible classes on evaluating both special linear
factors on the norm diagonal. This calculation gives the underlying
multiset for a parameter in the tensor coordinates of `GlobalGL.TensorFormula`.

For a positive continuous Weil norm $\nu$, write $x=\nu(w)^{1/2}$.
The `j`th character `WeilNorm.arthurWeight` takes the value
$x^{n-1-2j}$ for $0\leq j<n$. The proof evaluates the integer power of
the unit character as $x^{n-1-j}(x^{-1})^j$. Substituting the four
entries of the norm diagonal into the polynomial defining `arthurEntry`
gives the monomial $x^{n-1-j}(x^{-1})^j X^j$. Its coefficient in degree
$r$ vanishes for $r\ne j$ and gives the character for $r=j$.

`diagonalWeil_tensor` applies the product basis calculation to the
resulting diagonal action. The first factor is `wdWeil` of the given
L-parameter, with the Deligne diagonal included. Its continuity as a
matrix representation follows by composing the continuous matrix map
with the linear map to endomorphisms. Each constituent of this first
factor contributes one twist for every weight of the second factor.

Over the local Weil subgroup with the Artin norm, if the first multiset
is a singleton with conjugate self-dual class $b$, then
`infinitesimalClasses_tensor` identifies the answer with all the classes
of `weilWeightString` for $b$ and $n$. The equality persists after
swapping the two special linear factors because their arguments coincide.
The calculation assumes a tensor formula for a given Arthur parameter.
It does not assert the existence of that parameter.
