# Character on a compact Cartan subgroup

`Langlands.RealReductive.DiscreteSeriesCompactCartanCharacterStatement` applies
to a discrete series `π` modulo the split component of an inner-type linear
real reductive group with connected `⁰G`. The split component acts on `π`
by the inverse of a continuous scalar character `η`. The product
`G = ⁰G × A_G` then makes the unitary restriction to `⁰G` irreducible.
The slice has the real reductive structure `S = R.zeroReductive hR`. Fix a
compact Cartan subalgebra `𝔱` of the slice, its Cartan subgroup `T`, and a
Haar measure `μ` on `⁰G`.

The conclusion chooses a regular Harish-Chandra parameter `λ` in the shifted
lattice and a function `Θ` on the slice satisfying `IsRegularCharacterFunction`
for `π` at `η` and `μ`. It supplies `IsDiscreteSeriesOfParameter` for the
restriction of `π`, with a Haar measure `μ₀` on `S.zeroGroup` pushing forward
to `μ` by the inclusion. On the compact-centre slice, `S.zeroGroup` is the
whole group. The positive roots
`Δ⁺` are those positive on `λ`, and `ρ` is their half sum. On regular elements
of `T`, the compact Cartan character formula gives

$$
\Theta(t) =
(-1)^q
\frac{\sum_{w\in W_K} \det(w)\,\xi_{w\lambda-\rho}(t)}
     {\prod_{\alpha\in\Delta^+}(1-\xi_{-\alpha}(t))},
\qquad q=\tfrac12\dim({}^0G/K).
$$

`IsDiscreteSeriesCharacterFormula` applies to the restriction of `Θ` to
`S.zeroGroup` and writes the identity with the denominator multiplied
across. Each shifted form `wλ − ρ` is the differential of a character on `T`,
and the root factors are nonzero at regular `t`. The infinitesimal character is
for the restriction of `π` to `⁰G`. On its Harish-Chandra module the centre
of the universal enveloping algebra of the slice acts by the algebra
character of `λ` with this positive system and zero split form.

Harish-Chandra, *Discrete Series for Semisimple Lie Groups II. Explicit
Determination of the Characters* (1966), Theorem 16, printed p. 96, gives the
discrete-series character with a fixed positive system and its chamber sign.
The theorem uses an acceptable semisimple group (§39, printed p. 90).
Lemmas 82–83, printed pp. 96–100, are part of the proof. Choosing the positive
system of `λ` gives the sign `(-1)^q`. Knapp, *Representation Theory of
Semisimple Groups* (1986), Theorem 12.7 (a)–(b), printed p. 436, gives the
compact Cartan formula and the infinitesimal character with analytically
integral `ρ`. Chapter IX, printed p. 310, identifies the compact Weyl group.

For connected groups with compact centre, pull back to the product of the
central torus and the finite semisimple cover on which `ρ` is integral.
Borel and Wallach, *Continuous Cohomology, Discrete Subgroups, and
Representations of Reductive Groups*, second edition (2000), II.5.1,
printed p. 40, uses the real form of the simply connected complex group,
and the proof of II.5.4, printed p. 41, gives the central torus
decomposition. The pullback is irreducible and square-integrable, and its
character on the compact Cartan is the product of the semisimple character
and the central torus character. The kernel is central and acts trivially
on the pullback. Every term of the shifted numerator restricts to the same
character on the kernel because the Weyl group fixes the kernel and root
characters are trivial there. The character formula identifies that common
restriction with the action of the kernel on the pullback, so the shifted
characters descend to `T`. The root factors also descend and the compact
Weyl group and `q` are preserved by the finite central cover.
