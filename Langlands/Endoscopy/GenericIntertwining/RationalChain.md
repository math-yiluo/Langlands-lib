# The Whittaker equation along a chain of rational parabolics

`RationalWeyl.Chain` describes a nonempty sequence of maximal moves from
the initial signed arrangement to $\sigma$. It uses one maximal split
torus, one level $K$, one family of scalar root measures and test sets,
and one ambient Whittaker character. The parabolics are dynamic parabolics
on rational points of a group over a nonarchimedean local field. Each
maximal step requires `MaximalInput`, either a reduction with the single
coefficient or a compact test giving that coefficient.

At each extension, `LiftProduct.Split` supplies the intermediate functional
and the two operators. `EntryStep` gives the three cocharacter positions,
block pairings, membership of the second representative in the level,
three triangular entry charts and their integral formulas for smooth
inducing data. `BlockPairings.entryStep` obtains the positions and level
membership when using the representatives of the two relative Weyl
classes chosen by `Level.choose`.

With the level hypotheses, `EntryStep.eq_comp` proves the operator identity
with its full representative correction. `Chain.coefficient` uses it in
`LiftProduct.Split.coefficient`, pulling back the final functional through
the correction and composing at the common intermediate functional. Each
move adds exactly its own label to the inversion set. Thus `Chain.whittaker`
gives, for any enumeration $l$ of this set without repetition,

$$
\left(\prod_{r\in l}c(r)\right)\Omega_{\mathrm{target}}(J_w f)
=\Omega_{\mathrm{source}}(f).
$$

This is the unnormalized coefficient reduction for AGIKMS,
arXiv:2410.13504v3, §§2.2–2.3, in particular p. 41. Only the splits
along the chosen chain are needed. The existence of the chart and
analytic data, the maximal cases and the scalar normalization are
separate from this induction.
