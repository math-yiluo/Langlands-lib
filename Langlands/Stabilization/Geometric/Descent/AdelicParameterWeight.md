# Coefficients at unipotent sources

This comparison relates the weights in the recursion of James Arthur,
*A stable trace formula I. General expansions*, (7.3), p. 94, to the
parameter sum in *A stable trace formula II. Global descent formulas*,
§6 (6.6)–(6.9), pp. 79–82. It uses the invariance under extension in II
(2.2) in the form proved by `ExtensionWeight.coefficient`.

For a rational parameter term `P`, `coordinates` chooses the character
coordinates supplied by `GaloisTransfer.triple_coefficient`. The global
coefficient data `P.data` use the ordinary datum over the pullback along
the projection of the Galois extension. `arthur_eq_weight` identifies the
complex image of this Arthur coefficient with

\[
  \frac{\tau(I)}{\tau(H)}\,|\operatorname{Out}(D)|^{-1}.
\]

Here `I` is the connected centralizer, `H` is the group of the triple,
and `D` is its extension datum. The factor contains no transfer value.

The intermediate lemma `ratio` treats ordinary data whose endoscopic dual
contains the ambient dual centre. In the absence of a twist the component
order of `kappaG` is one. The ambient fixed centre lies in the endoscopic
fixed centre, and ellipticity gives equality of their neutral subgroups.
Multiplication of relative indices expresses the endoscopic component
order as the ambient one times the barred centre order. The fixed
coordinates then reduce Arthur's expression to `kottwitzCoefficient`.
For `P` the inclusion follows from its centralizer coordinates and the
parameter condition. The comparison for the auxiliary datum and the
coefficient formula for the triple give the displayed weight.

If the endoscopic dual equals the ambient dual, surjectivity onto the
Galois group gives equality of the extension groups as well. The two
centre models compute the same positive Tamagawa factor and the outer
group is trivial. Thus `weight_principal` gives weight one.

`UnipotentSource.WeightMatch` specifies the data needed at a source
index. For a proper index it asks for an `ExtensionWeight` diagram from
`P.data` to the data computing the representative's weight. For a
residual index it asks for equality of the dual groups. The two
calculations above yield `UnipotentSource.weight_eq` in these cases.
The comparison assumes this match and does not assert existence of a
matching index or any equality of stable coefficients.
