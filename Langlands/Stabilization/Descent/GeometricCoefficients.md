# Recursive geometric coefficients in orbital coordinates

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 2, VI.5.1–2 (pp. 692–694) and VI.5.4 (p. 696), use two finite
sums before transferring a distribution. These sums have different
index sets. `Input.invariant` adds the invariant coefficients of the
rational conjugacy classes in one stable class. `Term.unionSum` adds
the lower stable coefficients over the **stable** classes on the
endoscopic space corresponding to that class. It uses
`StableCorrespondence.endoscopicClasses`, so multiple witnesses to
correspondence do not multiply a summand.

## Coordinates and inputs

Work over a number field at fixed \(V\), in a single component with
chosen origin. The component of `Endoscopy.Global.Setting` gives a
connected reductive group with a simply connected cover of its derived
group. The twist on the group, its normalizing dual matrix and the
central cocycle are supplied in `Triplet`. The quasi-split inner case
requires a quasi-split group, a geometrically inner twist and a cocycle
locally cohomologous to one. This uses vol. 1, I.1.7 (p. 11) and the
global quotient by the localization kernel in vol. 2, VI.3.1 (p. 644).
`Level` records a hyperspecial space with the pinning condition at
each finite place outside \(V\). The archimedean places belong to \(V\).

`Input` takes the coefficients of VI.2.7–8 (pp. 641–644) in chosen
measure coordinates on the ordinary orbital quotient. Its `coeff`
argument is indexed by classes downstairs, including when auxiliary
central-character coordinates are used. The ordinary orbital tests
and the finite rows expressing stable orbital forms in terms of
ordinary orbital forms are inputs. `Input.stable` takes the quotient
of the ordinary test quotient by the common kernel of these rows.
`IsStable` means that a functional vanishes on this kernel.

`Family` takes one representative per included equivalence class of
global twisted endoscopic data. The checks are ellipticity, relevance,
and inclusion of inertia at every finite place outside \(V\) in the
chosen unramified presentation. Relevance is an input predicate intended
to express existence of a rational point on the endoscopic space and
relevance at every place (VI.3.1). In the quasi-split inner case the
maximal datum, recognized here by equality of dual groups, is omitted.
Each `Term` gives the lower group, the Galois dual model with the
prescribed outer action and its local models, the norm charts at \(V\)
and the matching rows. `transferDescent` constructs the linear map
on test quotients from existence and determination of matching tests.
The scalar is `Coefficient.mwCoefficient` for this datum, using the
ambient projection to the Galois group.

## Recursion

For a system closed under these lower settings, write \(T_i(d)\) for
`System.transferred` with a chosen family of sections of the stable
test quotients. In the summand indexed by \(j\), evaluate the sum of
the lower distributions on a representative of the transferred test,
then multiply by \(i(\tilde G,\mathbf G'_j)\). This explains the two
dual maps in `Term.contribution`. A stable lower functional takes the
same value on all such representatives.

`System.stableWith` recursively forms \(A_i-T_i(SA)\) on quasi-split
inner entries. Every recursive call decreases the Lie dimension of
the simply connected cover, as certified by `Term.smaller`.
`System.SA` takes linear sections chosen by surjectivity. `System.AE`
forms \(T_i(SA)\) on every entry, adding \(SA_i\) itself in the
quasi-split inner case as prescribed by the remark in VI.5.4.

These are definitions in specified coordinates. They produce elements
of the algebraic dual of the orbital quotient. They do not assert that
such elements have geometric support or that the recursively defined
functional is stable. The finiteness witnesses, realization of the
twists and charts as the intended ones, compatibility of the levels
and auxiliary coordinates, inclusion of the ramified places, and
identification of the input rows and coefficients with the analytic
ones are needed for application to the trace formula.
