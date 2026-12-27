# Cameral defect and affine rank on the pointed anisotropic chart

`PointedCameralRankStatement` specializes the comparison in Ngô,
*Le lemme fondamental pour les algèbres de Lie*, §§4.8.4 and 4.9.1–4.9.5,
to the geometric points used for the levels of §5.6.6. This is a derived
conditional statement. Ngô defines the Picard stack of $J_a$-torsors in
§4.3.1. The rank correction comes from choosing a trivialization at a
regular semisimple point (§4.5.6). The marking torus acts by changing
that trivialization, and the quotient stack recovers the original Picard
stack (Proposition 4.5.7).

## Chart and assumptions

The original curve is smooth, proper and geometrically connected over a
field in good characteristic for the reduced root datum. Take the toral
twist by a finite group with a finite étale surjective splitting cover,
the commutative group with dilation and a regular root evaluation. Its
full twist by the line bundle \(D\) must be smooth and affine. The
parameter is the universal evaluation of a representation of the base.
On the pullback curve take the changed representation and a map of regular
bases commuting with the inclusions. The pointed space uses a fixed mark.
Its monodromy stratification and labels are given by `IsPointedMonodromy`.
The inverse image of the anisotropic open must be the restriction to
indices with vanishing cocharacter invariants. The original cameral defect
must satisfy `DeltaExtensionInvariant`.

The three geometric premises are explicit.

* `PicardDiscProductStatement` compares the stack kernel, whose objects
  retain a trivialization after extension of structure group, with the
  product of the local kernels on completed discs.
* `UnframedPicardPremise` supplies a model for the sheaf of classes when
  sections embed into a finite étale group.
* `NeutralNormPropernessPremise` supplies properness of the neutral Picard
  group for the induced fixed group with the specified norm data and
  geometric hypotheses.

A geometric point \(z\) of the resulting open has anisotropic test group.
Using a basis of the cocharacters, form the fixed torus for the second
subgroup of its label. The rank conclusions require this torus to be
finite and formally unramified. The statement also gives a sufficient
condition, invertibility of the order of that subgroup in the geometric
field. Good characteristic alone is used for the Weyl group order.

## Conclusions

Let \(g\) forget the marking and map to the original regular base, and let
\(m\) be `cameralDelta` there at \(z\) composed with \(g\). On the test
curve the full twisted centralizer admits a comparison with the cameral
disc property whose stack kernel has dimension \(m\). The affine rank of
the unframed group of classes is \(m\). Here `HasPicardAffineRank` uses
Chevalley ranks of a representing group. For every \(n\), membership in
level \(n\) is equivalent to unframed affine rank \(n\). At each regular
mark the marking group has dimension \(r=\operatorname{rank}_{\mathbb Z} M\).
For every rigidified representation the same membership is equivalent to
its affine rank being \(r+n\), with unspecified abelian rank.

There are local section arcs at all geometric points of the curve, with
finite cameral algebras and nonzero discriminant. The finite set \(S\)
outside the regular open is precisely where the discriminant order \(d_x\)
is positive. The conductor \(c_x\) satisfies `IsArcConductor`, including
independence of the cameral lift and the special fibre split rank formula.
With \(\delta_x\) the local Lie defect dimension, the statement gives
\(2\delta_x+c_x=d_x\) at every point and

\[
 m=\sum_{x\in S}\delta_x,\qquad
 2m=\sum_{x\in S}(d_x-c_x)
    =|I|\deg D-\sum_{x\in S}c_x .
\]

Here \(I\) indexes all roots. The last equality is in the integers.
