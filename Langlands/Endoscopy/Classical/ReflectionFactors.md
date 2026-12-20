# The classical spectral inputs

`Tower.factor` turns a common-closure `GradedPair` into the `GradedFactor`
of `GenericIntertwining.ClassicalMaximal`. Its two denominators are the
Euler determinants of the pair and its dual on inertia invariants in the
monodromy kernel. `Regular` asks for both to be nonzero at one, just as
required by `RegularL`. The epsilon function uses the normalized system
including the quotient correction. Its differentiability follows from
`commonClosureSpectralAnalytic` and analyticity of the corrected epsilon.

At the argument given by the weight times $s$, `factor_gamma` recovers
`GradedPair.gamma`, and `factor_inverse` gives the reciprocal of the
modified gamma representative by substituting the reciprocal Euler
denominator. These identities concern the specified functions, with no
interpretation of the value of a representative at a pole.

## Maximal parabolic and classical line

Take $X$ of dimension $k$ over $E$, the residual standard parameter $Y$
of dimension $n$, and the pure parameter $R$ over $F$. The two inputs in
`maximal` are `grade X Y` over $E$ and `second R` over $F$, of weights
one and two. In `sourceMaximal`, $n=N_0$ is chosen from the family and
residual rank and the GL field is selected by `inducing`. The GL field
is the diagram field for unitary groups and the base field otherwise.
In particular, for nonsplit even orthogonal groups the GL induction
constant is one even when the Weyl constant uses a quadratic extension.

`induction_constant` uses the dimension before induction. `source_constants`
computes both constants. If $c=\lambda(E/F)^{kn}$ and $b$ is the product
of the rank-one constants, `classical_coefficient` gives $c/b$ times the
two ordinary gamma factors at $s=vz$ and $2s$. `classical_normalizer`
gives $b/c$ times the two inverse modified factors at these arguments.
`table` installs the single-block data in a signed classical table,
preserving the original pair entries. `line_step` proves that every
single-block step is recovered when the residual dimension and inducing
extension constant are common to the table.

## The refined diagram

`mixedPair_eq` and `inducedMixed_eq` identify the pair and the induced
factor of `CoTempered.MainDiagram` with the Arthur specialization of
`ReflectionArtin`. The induced mixed factor already lives over the base
field. `diagram_multiplier` uses the computed Weyl constant and the two
modified factors. `star_diagram` specializes to the actual maximal and
refined multipliers of §6.5.1. It leaves $R$ common and changes the
residual input from the parameter associated to $\psi_0$ to
$\phi_{\pi_0}$. These diagram identities need no regularity at one.
The formulas are uniform in $R$, so they apply to either classical
square or to signed tensor induction.

## Source

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`,
§§1.7–1.8 pp. 25–26, §2.2 pp. 39–40, §6.5.1 Steps 1–3 and A.5
pp. 147–148. The construction compares the representation and root
calculations with the Library's parameter and spectral interfaces. It
does not assert an analytic comparison with raw operators.
