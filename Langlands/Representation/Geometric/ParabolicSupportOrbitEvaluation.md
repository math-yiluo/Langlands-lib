# Evaluation of the orbit comparison on a parabolic support class

For two standard parabolics of a p-adic general linear group, the
specified support filtration on smooth induction is compared with its
compact model using compactness of the parabolic quotient. The
closed-subgroup Mackey isomorphism then identifies the successive
quotient with compact induction from the actual orbit stabilizer.

`parabolicInductionSupportOrbitIso_eval` computes this comparison on the
class of an upper support section. Passing from the smooth model to the
compact model keeps all function values. The compact orbit restriction
evaluates the section at the product of the inverse orbit representative
and the target parabolic element. This is the restriction map of the
geometric lemma of Bernstein and Zelevinsky (1977), §5 (proof of Theorem
5.2, printed pp. 460–462).

`parabolicJacquetSupportClass` takes the Jacquet class of an upper support
section and then projects to the successive quotient of the Jacquet
images. Every vector of that quotient has this form, by surjectivity of
the quotient projection and the definition of the upper image.
`parabolicJacquetSupportOrbitIso` first applies normalized Jacquet
exactness to identify the successive image quotient with the coinvariants
of the support quotient. It then applies the orbit comparison on those
coinvariants. On an upper support representative the result is the
coinvariant class of its restriction, by the evaluation formula above.
