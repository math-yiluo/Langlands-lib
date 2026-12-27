# Whittaker equations along a signed gallery

This is a common-Levi reduction for the nonarchimedean classical
comparison in AGIKMS v3, Theorem 1.8.1 and §§2.1–2.3. It uses the
normalization of §1.7 and the regularity criterion of `RegularFrame`.

`SameLeviFamily.CoefficientGallery` follows a shortest gallery from the
source, appending an adjacent step only when the distance increases by
one. Each step carries a `MaximalMove` of signed permutations and a
`CoefficientRelation` for the corresponding unnormalized entry. The
two consecutive steps share the intermediate functional. Each step has
its own connected continuation set containing a neighborhood of zero.
The empty gallery keeps the same tests at both ends.

`reduced` forgets the analytic data to the signed `ReducedPath`. Its
enumeration theorem identifies the labels with the inversion set without
repetitions. `near` gives the complete coefficient identity
$$
\left(\prod_{r\in l} c_r(z)\right)u_{R,z}(J_{R|P}(z)f)=u_{P,z}(f)
$$
on one punctured neighborhood for all input sections. For the empty
gallery, meromorphic uniqueness continues the diagonal. For a last
step $Q\to R$, use the length-additive split viewed from $R$ and
`MeromorphicEntry.comp` to continue $J_{R|P}=J_{R|Q}J_{Q|P}$.
The uniform equation of the last step applies to $J_{Q|P}(z)f$.
Multiplication by the preceding coefficients finishes the induction.

`ReflectedLine.ordinary_of_gallery` uses the graded Shahidi factors as
the step coefficients. `MatchesGrades` at zero identifies their germs
with the signed table, and `Transport` supplies its stability. The
source test is the Jacquet functional, and the target test is its
counterpart pulled back via the left translation of the Weyl lift.
The resulting product identity gives the literal `WhittakerEquation`
through `ReflectedLine.ordinary`.

For the determinant-minus-one branch, `exceptional_of_gallery` uses
the Jacquet line of the residual lift. `jacquetBack` puts it on the
original model, inserting $L(\varepsilon)$ on the source and aligning
the target. The original self-lift supplies the normalizer and the
ambient operator in `ExceptionalEquation`. Membership of both
representatives in the compact subgroup is required.

Both applications require the reflected line data, the gallery product
laws, a gallery of local comparisons for the specified endpoint tests,
and the stated grade and transport hypotheses. The construction does
not establish the individual maximal comparisons or their realization
for all generic tempered data.
