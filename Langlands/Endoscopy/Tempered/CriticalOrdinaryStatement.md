# Ordinary comparison on the simple datum of the twisted family

`CriticalOrdinaryStatement` specializes the ordinary argument at the site of a selected simple datum in an adelic endoscopic family. The diagram of the twisted family supplies the ordinary site, its quasisplitness and its residual distribution. The parameter is `E.linear assembled deg`. Its radius and class are computed in the ambient Hecke parameter, with the transfer of this particular datum used for regrouping.

## From the diagram to the Hecke comparison

Assume the named principal, descent, fibre and level implications and their listed inputs. Fix the diagram inputs, a simple family with its resolutions, a selected datum and principal data for its site. At the specified radius assume a stable expansion of the residual form with the ambient family's stable class coefficients. This is the stable part of the ambient expansion in `CriticalAmbientStatement`. Also assume that grouping the diagram's invariant level coefficients by class agrees with the simple family's invariant coefficients on all tests at every sufficiently large level.

Use an ordinary Levi family in the specified zero-dimensional space, with the indicated finite indices, common norms, character conditions and completeness at each admissible level. The first conclusion gives the ordinary expansions and specialization through the selected embedding. The resulting invariant class coefficients at the chosen radius agree with those of the simple family.

## From the levels to the component comparison

Fix the predicted distributions on the simple data, the product, sign and sigma inputs, a homomorphism into the selected datum with a realization and selection, and an archimedean index. Use component forms on the resulting parameter at the distinguished place. Assume their identities, the rank-one cover in the nonregular cases and the equality of the selected weight with the Arthur coefficient of the given global data. The ordinary comparison uses these data directly. It does not assert that the forms realize prescribed local distributions.

The conclusion selects Weyl fibres with at most one regular class in each. For given operator and endoscopic functions use the elliptic representatives provided by the sigma input. On each fibre with a regular class require a linear product realization at one such class. On each fibre with an elliptic representative require `FibreDescent.Endoscopic`. For every symmetric test require cofinally many levels where every realization of the test at an admissible level has the radius and regular regrouping data. At those levels require the elliptic regrouping for every simultaneous family of level matches. Here the principal value in the elliptic expansion is replaced by the prediction at the selected datum. With these inputs the conclusion is `ClassicalComparison` on the same parameter, functions and component forms. Existence of the level matches and agreement of the original principal value with the simple stable value follow from the principal comparison.

This conditional deduction leaves the construction of the lift, component products and individual level terms separate. It gives no local scalar value.

## Mathematical origin

The ordinary difference comes from the connected comparison by Hecke classes followed by the two expansions on component fibres. The use of the same embedding in the two sums matters for unitary groups.

* J. Arthur, *The Endoscopic Classification of Representations*, (3.2.3), pp. 134–135, §3.3 pp. 141–145, §§4.3–4.5 pp. 185–209 and §5.2 pp. 263–265 (`arthur-2013-endoscopic-classification`, SHA-256 `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`).
* C. P. Mok, *Endoscopic classification of representations of quasi-split unitary groups*, v5, §4.3 pp. 92–94, §§5.5–5.7 pp. 117–135 and §6.2 pp. 160–162 (`mok-1206-0882-v5`, SHA-256 `48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`).
