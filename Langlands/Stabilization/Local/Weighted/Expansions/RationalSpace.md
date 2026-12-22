# Logarithmic germs and orbital coefficients for rational roots

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
II.3.3–4, pp. 282–284, replaces the roots in II.3.1–2 by the restrictions
associated to a function $B$ or a system $B_{\mathcal O}$. The former uses
unipotent distributions in the untwisted group. The latter uses geometric
distributions on a fixed semisimple fibre. In both cases use the distinct
nonzero restrictions as the input root set.

## Coordinates and logarithms

Choose a positive integer $N$ clearing the denominators of the finitely many
rational restrictions. In split coordinates `S` is the set of numerators
$m=N\alpha\in\mathbb Z^I$. Use `classes S n` with the prescribed dimension
difference $n$. Multiplication by $N$ preserves real independence and gives
an isomorphism from the integral span of any list of rational roots to the
integral span `J` of its numerators. Thus equality of these latter lattices
is precisely the required equivalence relation. This indexing also works
when no independent list of length $n$ exists.

`rationalLog F N m` uses the representative
$$\log\big|\exp\langle m/N,\log t\rangle-
(\exp\langle m/N,\log t\rangle)^{-1}\big|_F$$
from `RationalCharacter`, with the residue-normalized absolute value. Near
one the inverse exponential factor equals the exponential with negative
argument. `rationalU` takes the complex span of germs of the products for
all permitted lists in the class. `atOne` allows Haar-null exceptions near
one. Values supplied by total functions away from the exponential chart,
and the totalized logarithm on the root walls, serve as representatives.

## Orbital generators

`rationalClassSum` sums the products over unordered bases of the class with
weights `b`. For II.3.4(1) and the corresponding formula in II.3.3, use the
signed Euclidean covolumes from `basisWeight` evaluated with the rational
roots and the modified vectors for the chosen orbit. When all signs are
counted, include $2^{-n}$ in `b` to count each choice up to signs once.
`rationalRhoJ` sends a normalized orbital basis element to the tensor of
this sum's germ with the image of the element modulo the kernel of induction,
then extends linearly. The kernel is computed using the test restriction
`r` at fixed Haar measures. For II.3.3 take the fibre of the identity.
For II.3.4 there is no assumption of a group $G_J$. The basis, restriction,
weights and membership of the class sums are explicit inputs. As in `rhoJ`,
the rank sign of the inverse expansion is external to this definition.
