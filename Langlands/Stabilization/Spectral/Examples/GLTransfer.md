# The transferred representation for twisted GL(n)

`GLTransferStatement` gives the coefficient form of the corollary (1) in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, II,
X.8.3, p. 1245. At the specified pair, the normalized irreducible term is

$$
\pi^{\tilde G}_{\rm disc,\nu}(c^V)
 = \sum_{G'\,:\,\omega_{G'_\sharp}\simeq\omega(c^V)}
 i(\tilde G,G')\,\mathrm{transfert}\bigl(\pi^{G'}_{\nu,st}(c^V)\bigr).
$$

Both sides are coefficient functions on the same spectrum of irreducible
adelic twisted representations. Each `transferredPart` sums over the source
labels mapping to this pair. The global coefficients `E.weight` are
unchanged by the character restriction. `selectedData` uses the local
root tests of `GLProjectionStatement`, including those at omitted places.

`SeparatesPair` states the finite character separation input for passing
from traces on the fixed displayed places to coefficients. For each
constituent at the pair, fix compact types in which tests with the omitted
unit can separate its character from any finite list of other characters
at that pair. This is an additional local hypothesis. Independence on
all sufficiently enlarged displays alone would allow the level to depend
on the finite list. The condition involves only the given spectrum and
test space, independently of discrete coefficients or endoscopic data.
