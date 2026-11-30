# Imaginary shifts of a full-source relative series

Fix standard Bruhat constant-term data `b` for an inducing index `I` and a target
index `J`, and a Bruhat cell `w` whose source intersection is the whole inducing
parabolic (`b.FullSourceIndex`). `FullSourceRelativeShiftStatement` takes a function
`ψ` on the adelic points and a family `S` of functions indexed by the complex
parameters of the inducing parabolic. For every point `g` the scalar function
`λ ↦ S λ g` is assumed meromorphic with a domain of holomorphy `D`
(`IsMeromorphicInCoordinatesOn`) that contains the imaginary parameters and does
not depend on `g`. For all sufficiently regular
parameters `λ` it is assumed to equal the relative Eisenstein series of `ψ` from
the target intersection parabolic to the parabolic of `J`, at the transported
parameter `b.transportedParameter w λ`. No property of `ψ` is used.

For every real linear coordinate system `e` on the real parameters of the inducing
parabolic, the statement gives a subspace `V` of the coordinate space and a
surjective linear map `L` from `V` onto the real parameter space of the parabolic
of `J` such that, for `v` in `V`,

\[
S(i\,e(x+v))(g) = h_J(g)^{\,iL(v)}\; S(i\,e(x))(g),
\]

where \(h_J(g)^{\mu}\) is the Iwasawa height character `hKJ.heightPower μ g` of the
parabolic of `J`. It also states that \(x \mapsto S(i\,e(x))(g)\) is continuous for
every `g`.

## Proof

For a full-source cell the source inclusion is an isomorphism
(`source_inclusion_isIso`), and the Levi conjugation of the cell induces a linear
isomorphism of parameter spaces, so the transport of parameters is bijective over
the complex numbers and over the reals (`transportedParameter_bijective`,
`transportedRealParameter_bijective`). It sends imaginary parameters to imaginary
parameters (`transportedParameter_imaginary`). Restriction of real parameters from
the parabolic of `J` to the target intersection parabolic is injective, because
every positive split point of the larger parabolic lifts to the smaller one. The
subspace `V` is the image, in the coordinates `e`, of the real parameters of `J`
under restriction followed by the inverse transport, and `L` is the inverse of this
injective map.

On the regular chamber the defining relative series satisfies the identity
`relativeEisensteinSeries_add_parameterRestrict`: adding the restriction of a
parameter of the parabolic of `J` multiplies the series by the corresponding height
character. Adding an imaginary parameter preserves the regular chamber. Both sides
of the shift law are meromorphic in the parameter, with domains of holomorphy
containing the imaginary parameters, so the identity theorem for the regular
chamber (`eqOn_of_regularParameter`) extends the equality to the imaginary
parameters. Continuity along the imaginary axis follows from holomorphy of
`λ ↦ S λ g` on `D` (`contDiff_comp_imaginaryParameter`).

## Source

The relative series is that of (4.1), and the cells with full source intersection
give the terms of (4.3), in P. Delorme, *On the spectral theorem of Langlands*,
Adv. Math. 426 (2023) 109107, §4.1, p. 16. The shift law is the covariance of
these terms under the split component of the target Levi, which Delorme uses in
the proof of Lemma 5.3, pp. 19–20. It is derived here from the defining series and
is not stated as a separate result in the source.
