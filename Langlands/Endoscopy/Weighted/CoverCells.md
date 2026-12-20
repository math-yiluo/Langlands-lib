# The weighted integral on the cover of the centralizer

This is the weight and parabolic integration step of J.-L. Waldspurger,
*À propos du lemme fondamental pondéré tordu*, §§4.3–4.4, pp. 142–147.
We use `CentralizerArrangement` for the two root arrangements in one
Euclidean space and `CentralizerCover.TorusModel` for a common integral
model $\mathcal S$ of the simply connected cover. Write $J$ for the
map from this cover to the connected centralizer $D$ and $j$ for the
inclusion of $D$ in the original group.

## Choices attached to the arrangement

`faceIndices` runs over all Levi spaces of the centralizer arrangement.
`faceScalar` is `dDescent` with the twisted Levi space, twisted central
space, centralizer Levi space and index, in that order. For the section
defining `chosenFace`, a chosen intersection point lies in the indexed
Levi space, hence in the centralizer Levi space. If the intersection
is empty, the empty face is obtained from zero. This proves face
membership even for zero coefficients.

`exists_coverCells` chooses a transverse offset, actual heights on the
original group and the centralizer, a face Levi for each selected face,
its inverse image under $J$, and the corresponding integral cocharacter
of $\mathcal S$. It uses `WeightProjection.weightProjection`,
`centralizerHeight`, `faceLevi`, `faceCover` and `TorusModel.exists_cell`.
The neutral units have origin one. Their levels on the Levis are the
inverse images of the ambient levels, compact by closed embedding and
open by continuity. On the cover the closed immersion follows from the
isomorphism with the integral cell's generic Levi.

`exists_heights` applies `twistedWeight_eq_sum_coverWeight` with the
positivity, face height, cover height and cover weight theorems. It
identifies the map of the actual centralizer heights with $j$ and indexes
the simultaneous factorizations by the subtype of Levi spaces. This
proves the formula in `Heights` for arbitrary such factorizations.

## The orbital integral

`Heights.family` uses the actual `heightRow` of each face, the chosen
measures and class factors, and `faceScalar`. For a Lie point $z$ of the
cover write $T_z$ for its stabilizer. `Heights.integral` proves

$$
 |D(z)|^{1/2}\int_{T_z\backslash D_{\mathrm{sc}}(F)}
  1_{\mathfrak k_{\mathcal S}}(\operatorname{Ad}(g^{-1})z)
  v_{\widetilde M}^{\widetilde G}(j(Jg))\,d\nu([g])
  = \sum_s d_s I_s(c_s),
$$

where $I_s(c_s)$ is the normalized weighted Lie orbital integral at
the selected class of the cell Levi. The sum precedes multiplication
by transfer factors. The hypotheses include characteristic zero,
continuous adjoint action, a closed orbit, a locally finite quotient
measure, `CellFaceStatement`, the class points and normalized group
measures, the stabilizer inclusions `InLevi`, equality of the selected
Lie images with $z$ and `CellRow.Comparison` at each selected class.

In `Heights.faces`, the Levi and unipotent maps commute by `levi_map`
and `radical_map` and the actual face heights. Equality of levels
handles the compact factor. Positivity on each face downstairs gives
`heightRow_weight`. The result follows by `CellFamily.coverFaces` with
the formula just proved. Thus the quotient weight agrees with the
restricted original weight on **every** representative. In the integral
one can use `Quotient.out` to select a representative and apply
`LieDescentRow.Faces.integral`. Restriction from the original group to
$D$, projection to the cover and comparison of their quotient measures
are separate steps.
