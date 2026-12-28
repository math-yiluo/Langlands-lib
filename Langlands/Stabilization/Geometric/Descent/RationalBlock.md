# An adapted basis for each rational contribution

Fix an orbital class \(a\) at \(S\) and the semisimple class \(c\) of
its label in the original basis \(A\). A separate change of invariant
basis can be used at each bounded rational lift of \(c\). The raw
projection gives a common way to measure the resulting contributions.

The formula is the invariant calculation of James Arthur, *A stable trace
formula II. Global descent formulas*, §1, pp. 11–16, (1.4), also used in
§2 (2.8). The central projection and elliptic coefficients are from
*A stable trace formula I. General expansions*, §2, pp. 27–30,
(2.4)–(2.6), and §7. The freedom to use separate bases is a consequence
of the calculation below.

## At a bounded lift

`RationalBlock` supplies a global descendant, its test space, basis and
coefficients with the inherited character, and ordinary germ transport
for the slice at the given lift \(s\). Its `BlockInput` requires the
correct semisimple orbit, conjugation compatibility, extension of the
unipotent forms to the ambient block span, descent of the original
block vectors into the unipotent span, and individual matching of the
prescribed orbital vectors. The unipotent family can contain nonorbital
forms. `Matches` asks for equality of the original orbital form with a
chosen unipotent form on matching tests. Such a coordinate exists by
orbital matching.

`data` installs this block, keeping the old bases elsewhere.
`value_eq` uses test lifting to identify the transported form, then
the invariance of transport and the orbital form under assembly.
For any matching coordinate \(b\), the resulting term has value

\[
 \frac{1}{|\bar G_{\bar s,+}(F)/\bar G_{\bar s}(F)|}
 \sum_{\alpha\in\mathcal O_S(b)} a_{\rm ell}^{H}(\alpha).
\]

Here \(\bar s\) is the quotient image of \(s\), and \(\mathcal O_S(b)\)
is the set of distinct labels in the local component orbit. The
denominator counts the quotient of rational points. `Rows` requires a
complete family of rational rows for this term, with their measures,
ratios and raw values realized by the same ambient raw family.

## Summing the contributions

`RawInvariant.onBlocks_fibreValue` compares projections before and after
assembly. Ellipticity of an orbital label depends only on its orbital
class. For an elliptic label relabel the same expansion, preserving
every rational index and mass. Off the elliptic set both functions are
zero. Given elliptic inputs, projection for the original elliptic label
implies projection after assembly. `fibreValue_of_block` applies the
complete row calculation in that basis. It assumes hyperspecial levels
outside \(S\) on the component of the lift and containment of the
integral levels at almost all finite places.

`RationalBlock.Selection` chooses such a lift, block, rows and matching
coordinate for each rational class with nonzero outer weight. The
function \(g\) has the corresponding value there and is arbitrary
elsewhere. Assume the preceding level conditions on every component,
the original elliptic inputs and the raw projection when the label is
elliptic. For any choice of rational representatives \(z_d\),
`Selection.weighted_eq` identifies \(i(S,z_d)g(d)\) pointwise with the
original fibre mass. `Selection.descent` deduces finite support of
these products and

\[
 a_{\rm ell}^{G}(A.\mathrm{orbital}(a))
    = \sum_{d\mapsto c} i(S,z_d)g(d).
\]

The outer levels are the images of the ambient levels. This argument
does not require simultaneous compatibility of the different blocks.
Constructing the germ and measured row inputs remains a separate
problem.
