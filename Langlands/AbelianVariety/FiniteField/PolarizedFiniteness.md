# Finiteness of polarized abelian varieties over finite fields

`polarizedIsoSetoid P S g d n` identifies two polarized data over `S` when
a polarized isomorphism preserves their ordered level. For a finite field
`k`, a fixed dimension `g`, positive polarization degree parameter `d`,
and nonzero level `n`, `finite_polarizedIsoClasses` proves finiteness of the
quotient over `Spec k`. The degree of the polarization in a datum is `d²`.
`trivialFullLevel` gives the level-one structure on any abelian scheme.

The projective embedding argument follows Tate, *Endomorphisms of abelian
varieties over finite fields*, §2, p. 136, and Mumford, *Abelian Varieties*,
Appendix I, Lemma 1, p. 243. Tate uses the cubic multiple of the
polarization, and Mumford uses the cube of an ample line bundle. The
formal argument counts bounded homogeneous equations for the canonical
cubic bundle and the images of its labelled torsion sections. These data
distinguish the polarized classes themselves.

`Datum.exists_cubicEmbedding` obtains the ground-field dimension of the cubic
sections from the dimension and vanishing of the geometric fiber cohomology.
It chooses a basis and uses `cubicFieldEmbedding` for the closed immersion.
`relativeLinearSystemTwistIso` identifies the pullback of the projective
twist with the actual cubic bundle.

`exists_boundedEquations_cubicEmbedding` bounds the degrees of the
homogeneous equations uniformly. The polynomials in that degree range
form a finite set because they lie in a finite-dimensional vector space
over `k`. For a kernel generated in that range, the subset of homogeneous
polynomials vanishing on it determines the kernel. A finite affine
subcover of the relative projective space gives finiteness of its
`k`-points. An affine chart has finitely many `k`-points by finite type,
and every point factors through a chart containing its image.

Each class is assigned an image ideal and a tuple of ambient points.
Equality of the codes gives equality of the kernel ideals after pulling
back along the isomorphism from relative to polynomial projective space.
It also identifies all labelled points, so
`Datum.IsCubicEmbedding.nonempty_polarizedIso_of_ker_eq` gives a polarized
isomorphism preserving the ordered level.

## Axiom audit

```text
'_private.Langlands.AbelianVariety.FiniteField.PolarizedFiniteness.0.Langlands.AbelianScheme.PolarizedFiniteLevel.finite_points_of_compact' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Langlands.AbelianVariety.FiniteField.PolarizedFiniteness.0.Langlands.AbelianScheme.PolarizedFiniteLevel.finite_boundedProjectiveIdeals' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Langlands.AbelianScheme.PolarizedFiniteLevel.Datum.exists_cubicEmbedding' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Langlands.AbelianVariety.FiniteField.PolarizedFiniteness.0.Langlands.AbelianScheme.PolarizedFiniteLevel.ker_comap_iso' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Langlands.AbelianScheme.PolarizedFiniteLevel.polarizedIsoSetoid' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Langlands.AbelianScheme.PolarizedFiniteLevel.finite_polarizedIsoClasses' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Langlands.AbelianScheme.PolarizedFiniteLevel.trivialFullLevel' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
