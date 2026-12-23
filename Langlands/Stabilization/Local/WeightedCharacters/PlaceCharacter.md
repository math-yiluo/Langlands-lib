# Stable and endoscopic weighted characters over a finite set of places

`PlaceCharacterStatement` gives the splitting step of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, X.4.7, pp. 1198–1199,
(1)–(2), using VI.4.2, p. 678 and VI.4.5(i), pp. 686–690. Fix the inducing
representation, a permissible spectral parameter and a global height $X$.
The measure space $H$ parametrizes the height fibre, with `height` giving
its local coordinates $X_v$ and $\sum_v X_{v,\tilde M}=X$ as in
`SemiGlobal.fibre`. Use the quotient measure on this fibre in the chosen
Haar frames. The argument works for arbitrary measured parametrizations.

## Local evaluations and transfer

`LocalCharacter` describes one local upper Levi space. The centre quotients
and elliptic data are those of `CentreTranslates`. For each height the
single-group input `J` is the non-invariant row of X.4.2 (pp. 1183–1186,
the local trace formula). `CharacterMaps.invariant` carries out the ordinary
recursion and `StableSystem.stable` carries out endoscopic subtraction with
a section of the stable quotient. Use these rows where they descend as in
X.4.3. The map `transfer` takes the stable image of an ordinary lift satisfying
the matching equations. Thus `endoscopic` is the sum of the stable evaluations
on transfers, with the local `iLevi` factors of X.4.4.

For the global support `P`, `PlaceCharacter` uses stable orbital classes on
each elliptic translate $j$, with matching maps for globally normalized
transfer. For each tuple $l=(\tilde L_v)_v$ of nonzero splitting determinant
$\delta(l)$, `PlaceSlice` records the subfamily that contributes to $l$,
with its original bottom, upper data and the square of fixed centres from
`PlaceTransfer`. Use $\delta(l)=d^{\tilde G}_{\tilde M_V}(\tilde M,l)$
from `PlaceSpaces.d` in common real coordinates. On the endoscopic side
use the elliptic local bottom for the localized datum. Where this is smaller
than $\tilde M_v$, this is the refined expansion of VI.4.5, p. 690, before
regrouping to $\tilde M_v$.

## Splitting

In `stable j q` sum over $l$ and the lifts $s$ in its slice with parent $j$.
For each lift multiply by $e_s(\delta(l))=\delta(l)/|\ker q'_s|$ and
integrate the tensor product of the local stable rows applied to the stable
constant term of $q_j$. This implements (1) on stable classes. Only $q_j$
matters. On transferred tests, integrability of every such term for every
input gives linearity, both per translate and after the global `iLevi` sum.

For a test $f$, `Factors` expresses the ordinary constant terms as pure
tensors $\otimes_v x_{v,l_v}$. `Compatible` is the constant-term identity
for transfer, in the matching normalizations of VI.4.5. `Converges` requires
integrability before summing over translates. The conclusion includes
integrability after local summation for each contributing tuple and gives (2)
$$
 \sum_j i(j)\,SI_j(f^j)=\sum_l\delta(l)\int_H
    \prod_v I^{\tilde L_v,\mathcal E}(x_{v,l_v},X_v)\,d\mu.
$$
For the identity translate of weight one this also isolates its stable term
by subtraction from the split expression. Identification of that expression
with the ordinary invariant character needs the separate local comparison.
The statement assumes the single-group rows and transfer maps. It neither
constructs the representations nor establishes analytic convergence.
