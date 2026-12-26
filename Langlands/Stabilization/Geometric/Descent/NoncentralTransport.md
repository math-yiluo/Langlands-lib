# Passing the noncentral comparison down a central extension

James Arthur, *A stable trace formula II. Global descent formulas*, §2,
Proposition 2.1 and the deduction following (2.4), pp. 18–22, reduces
both assertions to the corresponding ones on a $z$-extension.
`EllipticTransport.noncentral` proves this implication for a central
extension $l:H\to G$ with the stated transport data. The deduction
itself works without a simply connected derived group hypothesis on
$H$. In the intended application $H=\widetilde G$ and the central data
upstairs are obtained by inverse image and character pullback.

## Semisimple parts

The central data use quotient maps $q:G\to Q$ and $r:H\to R$.
`ExtensionLabels` requires a representative of each transported
ordinary semisimple class whose image under the localized map of $l$
lies in the original class. `central` uses `centralΓ_iff` and
`central_projectClass_iff` with the rational component comparison to
show that the two tests for centrality in the respective quotients agree.

`transfer_mem` reads a transfer row as ordinary coordinates of an
extended basis vector. Transport preserves these coordinates, so every
label in its support maps to a label in the support upstairs. Consequently
centrality of the extended label upstairs implies centrality downstairs.
In particular an unstable, noncentral label stays unstable and noncentral
by this implication and `BasisTransport.stable_iff`.

## Admissibility and the reduction

Assume the test, basis, proper transfer and variation hypotheses of
`EllipticTransport` and constancy of the Weyl tuple on the upper parts.
An ordinary basis vector is nonzero on some test. At an admissible part,
local variation gives an admissible test with that same nonzero value.
Its support meets the part by the support theorem of `localization`,
so the lifted support meets the transported part. Admissibility of the
lift and the Weyl tuple condition give admissibility of the whole upper
part. For an extended vector the ordinary coordinates of that vector
have nonempty support, giving the required ordinary index.

For a solution of the common coefficient system, assume equality of the
invariant elliptic forms on admissible tests under the test map. The
coefficient identities of `EllipticTransport` now allow both assertions
to be read upstairs. On the extended elliptic sets use the hypothesized
noncentral comparison for $H$. Outside those sets the support conclusions
of the geometric coefficient recursion kill the endoscopic and residual
coefficients, and the invariant input is supported on the ordinary
elliptic subset. Thus there is no requirement that the two extended
elliptic sets map onto one another.

This proves a reduction. The construction of the transport data, the
invariant form identity and the two assertions for the upper group are
separate mathematical inputs to the implication.
