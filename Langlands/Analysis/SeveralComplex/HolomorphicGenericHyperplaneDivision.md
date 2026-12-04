# Holomorphic division from generic hyperplane vanishing

`exists_holomorphic_quotient_of_generic_hyperplane_vanishing` concerns a
function \(f\) holomorphic on an open set \(U\) of a finite-dimensional complex
normed space, with values in a complex Banach space. It takes a finite family of
nonzero continuous linear forms \(\ell_i\) and constants \(c_i\), pairwise
transverse in the sense that for \(i \ne j\) there is a vector \(w\) with
\(\ell_i(w) = 1\) and \(\ell_j(w) = 0\). Equivalently, \(\ell_i\) is nonzero on
\(\ker \ell_j\). Suppose \(f\) vanishes at every point of \(U\) on a hyperplane
\(\ell_i = c_i\) that lies on no other hyperplane \(\ell_j = c_j\). Then there is a
function \(q\), holomorphic on \(U\), with
\(\bigl(\prod_i (\ell_i(x) - c_i)\bigr) \cdot q(x) = f(x)\) for all \(x \in U\).

On the tangent space to one hyperplane, each other defining form is nonzero.
Its nonzero locus is open and dense, so a direction exists in the common
nonzero locus of all those forms. Moving along this direction inside the
chosen hyperplane approaches any of its intersection points while avoiding
the other hyperplanes. Continuity of \(f\) along these lines gives vanishing
on the whole hyperplanes within \(U\). Division by their product is then the
Library's `exists_differentiableOn_smul_eq_of_vanishes_on_hyperplanes`.

In the regrouping argument of Mœglin–Waldspurger, *Le spectre résiduel de
GL(n)*, §III.2, pp. 653–656 (`moeglin-waldspurger-1989-residual-spectrum`),
the vanishing of the regularized numerator (7) on each equality hyperplane is
checked at general points, away from the other pole hyperplanes. This module
supplies the continuity step that extends it to the whole hyperplane before
division.
