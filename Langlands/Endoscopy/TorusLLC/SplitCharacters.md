# Continuous characters of split tori

Let \(F\) be a field with a topology making it a topological ring. Let \(T\)
be a split torus over \(F\) and write \(X_*(T)\) for the lattice of
cocharacters **over \(F\)**. The points \(T(F)\) carry the affine point
topology of `Cover.TorusPoints`. Write \(\mathcal X(A)\) for the group of
continuous homomorphisms \(A\to\mathbb C^\times\), with pointwise multiplication.

`splitCharacterEquiv` is the group isomorphism
\[
  \mathcal X(T(F)) \longrightarrow
    \operatorname{Hom}_{\mathbb Z}(X_*(T),\mathcal X(F^\times)),
  \qquad \chi\longmapsto \bigl(\nu\longmapsto (u\longmapsto\chi(\nu(u)))\bigr).
\]
The character groups are written additively in the type of the equivalence.
No topology on the space of characters is needed.

The addition on the target is pointwise. To use the inverse equivalence
in a noncomputable section, enable this instance locally with
`attribute [local instance] Langlands.Endoscopy.TorusLLC.characterMapsAdd`.
The map `restrictCharacter` evaluates on cocharacters. For pullback along
a morphism of tori on rational points, see
[`restrictRationalCharacter`](Uniqueness.md).

## Evaluation and restriction

`gmUnits` identifies the affine points of the multiplicative group with
the units of \(F\). Its continuity follows from `Gm.continuous_affineUnitsEquiv`.
For the inverse, `Gm.continuous_affinePointsEquiv_symm_rational` gives continuity
on rational points. The homeomorphism `rationalPointsAffineHomeomorph` changes
the test object without changing the underlying scheme map. Naturality of
`Gm.pointsEquiv` therefore identifies the composite with the inverse of
`gmUnits`.

`cocharacterPoint` applies a cocharacter to the point corresponding to a unit.
It is continuous, respects postcomposition, and takes addition of cocharacters
to multiplication of points. These facts define `restrictCharacter` even for
a group scheme without a splitting.

## Reconstruction and continuity

For a splitting with finitely many indices, the sum of the composites of
the projections with their coordinate inclusions is the identity. Evaluating
this identity gives `split_points_prod`. There are cocharacters \(\nu_i\) and
continuous homomorphisms \(p_i:T(F)\to F^\times\) such that
\[
  x=\prod_i \nu_i(p_i(x)).
\]
Applying a character proves `split_character_ext`.

For an additive family \(b\) of characters of \(F^\times\), the pairing
\((u,\nu)\mapsto b(\nu)(u)\) is bilinear on the additive versions of the
groups. `splitCharacter` uses the tensor lift of this pairing after the
inverse of `TorusPointsTensor.tensorPointEquiv`. The pure tensor formula
gives `splitCharacter_apply`, namely \(\chi_b(\nu(u))=b(\nu)(u)\).
Thus the value of \(\chi_b\) at \(x\) equals the finite product
\(\prod_i b(\nu_i)(p_i(x))\), proving continuity. The pure tensor formula
and `split_character_ext` give the two inverse identities. Multiplication
of characters commutes with restriction pointwise.
