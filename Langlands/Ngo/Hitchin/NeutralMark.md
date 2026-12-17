# Component labels and torsors on a closed fibre

These constructions implement the finite stalks in the argument of Ngô,
*Le lemme fondamental pour les algèbres de Lie*, Lemma 4.10.2, pp. 71–72.
We work with actual group schemes. The application to a family requires
labels that vary over an arbitrary parameter scheme.

For an affine group scheme locally of finite type over an algebraically
closed field, `Neutral.componentHom` maps the group scheme to the constant
group scheme on the finite quotient of rational points by the points of the
identity component. The quotient is constant on connected components, so
`ComponentConstant.ofRationalGroupHom` gives this morphism. Every component
has a rational point. The locally constant label of any point therefore
identifies its component by `label_componentHom`. Thus a test maps to the
unit precisely if its image lies in the identity component. Every label on
any test lifts, by gluing rational representatives on open fibres of the
locally constant function. `componentQuotient` records this in `QuotientData`.
The all-test conditions transport along isomorphisms and arbitrary base change
by the point equivalence of a pullback.

`closedRange` identifies that component in a closed fibre with the inverse
image of the given relative neutral subgroup. The residue-fibre equality
makes the source connected there and the immersion closed. The isomorphism
from the ground field point to the residue field point preserves these
properties, giving the identity component by `IdentityComponent.range_eq_identitySet`.

For a torsor under an affine group, `markExists` extends its restriction
along the quotient using `Along.exists_extension` and `twistedTorsorStatement`.
The resulting torsor of labels is finite étale by fpqc descent along its own
projection, using the shear isomorphism and affineness of the projection.
It is surjective as a torsor. Wherever the original torsor has a point,
translate that point using a lift of the desired change of label. Simple
transitivity on labels and the kernel criterion give the equality test in
`Mark.eq`.
