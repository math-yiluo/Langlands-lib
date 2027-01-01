# The exponential germ rule is multilinear

`nonstandardExponential` proves `NonstandardExponentialStatement`, the
extension argument for the descent in Mœglin–Waldspurger, *Stabilisation
de la formule des traces tordue*, vol. 2, VI.5.6, p. 699, just before
the comparison theorem. It assumes a chart `C` and the two conditions
in `C.GermConditions` on extensions and support.

Given a family $f$ of Lie algebra tests, choose a group test $\phi_f$
whose realization on the exponential graph agrees with
$\prod_{v\in V} f_v(Y_v)$ near every nilpotent tuple. For the reference
compacts $K_v$ of the chart, set
\[
  H(f) = \left(\prod_{v\in V} dg_v(K_v)\right)
     \mathrm{SA}^{G}(V,\{1\})([\phi_f]).
\]
This is `C.value dg` applied to $\phi_f$, with `Ordinary.unipotent`
giving the coefficient at the stable identity class.

Two extensions of $f$ agree on the exponential graph near each
nilpotent tuple. Intersect their neighborhoods at that tuple and
subtract. The difference has zero pullback germ, so the support
condition gives zero for its coefficient. Multiplication by the
product of the local Haar masses preserves this equality. Thus
`independent` gives the same value for every extension.

For fixed $Y$, `testAt Y` composes the linear evaluations at $Y_v$
with the multilinear product. Consequently adding two extensions with
all but one test fixed gives an extension for the sum in that slot.
Scaling an extension works in the same way. Independence lets us use
these sums and scalar multiples in place of the chosen extensions.
Linearity of `C.value dg` now proves multilinearity of $H$. Any other
form satisfying `C.Represents dg` agrees with $H$ on every family $f$
by evaluation on $\phi_f$, proving uniqueness.

This argument constructs the form on products of tests. Stability and
the comparison between two groups in VI.5.6 are separate questions.
