# The ordinary Lie kernel implication from uniform Lie units

`OrdinaryKernelStatement` states that the uniform local unit identity
[`LieTrace.OrdinaryUnitStatement`](../LieTrace/OrdinaryUnit.md) implies
[`OrdinaryKernels`](OrdinaryReduction.md) in universe zero. Both fields
and the algebraic closure in the local conclusion range over `Type`,
as in the unit statement.

The unit input is for the quasi-split group as its own inner form, with
the prescribed pinned duality, reductive integral models, normalized
transfer factor, unit ambient masses and corresponding torus measures.
Its residue characteristic threshold depends only on the rank bound.
It supplies the comparison for the two hyperspecial Lie indicators
simultaneously on all regular rows.

The conclusion concerns an arbitrary characteristic-zero nonarchimedean
local field, an ordinary context \((G,S,H)\) with \(S\) the quasi-split
form, `OrdinaryGeometry C D` and compatible kernels \((P,R,Q)\) for the
same unitary additive character. It imposes no residue bound or good
reduction at this field. For each \(y\) in the row set and each regular
\(z\) of \(G\), [`LieKernel.OrdinaryComparison`](../LieKernel/Comparison.md)
requires finite orbit presentations and, for every such presentation,
\[
 \gamma_P\sum_{x}\Delta(y,x)\widehat\imath_P(x,z)
 =\gamma_Q\sum_{y'}\sum_{w}\frac{\Delta(w,z)}{m(w)}\widehat\imath_Q(y',w).
\]
Here \(x\) runs through the image fibre of \(y\), \(y'\) through the stable
class of \(y\), and \(w\) through the reverse image fibre over \(z\), all
modulo rational conjugacy. The number of rational orbits in the stable
class of \(w\) is \(m(w)\). The factors omit \(\Delta_{\mathrm{IV}}\).
Empty fibres are included.

This implication combines the comparison of Waldspurger, *Le lemme
fondamental implique le transfert* (1997), §1.2, p. 155, with the
local-to-global reduction of §1.4, p. 156, and §§10–11. The global
argument of §10.4, p. 216, has additional hypotheses on the global
datum and an auxiliary elliptic place. They are internal to that route
and are absent from this local conclusion. The normalized auxiliary
input follows the conventions of Waldspurger, *L’endoscopie tordue
n’est pas si tordue, intégrales orbitales* (2006 manuscript), §1.6,
p. 12, and §§4.7 and 4.9, pp. 51–52. In particular it fixes the constant
allowed in the unit relation of the 1997 paper, §7.5, p. 195.
