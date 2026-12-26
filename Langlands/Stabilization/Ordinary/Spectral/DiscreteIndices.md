# The elliptic indices in the discrete induction

Arthur, *A stable trace formula I*, §4, pp. 57–58, distinguishes the
adelic elliptic classes from their subsets unramified outside \(V\).
In §7, p. 101, (7.11), the proper sum is indexed by
\(\mathcal E_{\rm ell}'(G)\), with \(\epsilon(G) S^G_{t,\rm disc}\)
written separately. `ProperClass S` removes just the principal class when
\(G\) is quasisplit. It keeps all classes when \(G\) is not quasisplit,
including the one for the quasisplit inner form when present. `isSelf_iff`
proves the criterion on any `RealizedRepresentative` by the equivalence
characterization of `Setting.Datum.IsPrincipal` and transport of ellipticity
and relevance.

`DimensionBounds` collects the two derived dimension comparisons and the
implication from an isomorphism with the quasisplit inner form to
principality. From these hypotheses `rank_lt` proves strict decrease for
the actual quasisplit auxiliary group of each proper term. It applies
`QuasiSplitAuxiliary.smaller` and uses the rank of `Geometric.Descent.Induction`
(cf. *A stable trace formula II*, p. 15). The rank is twice the derived
dimension of a selected component plus one for a non-quasisplit group.
The designated quasisplit component witnesses quasisplitness of the
auxiliary K-group, and `QuasiSplitAuxiliary.smaller` compares dimensions
on all components. Thus an equal-dimensional move is allowed only from a non-quasisplit group
to a quasisplit one. This comparison concerns the recursion in (7.11) and
uses no local or global stabilization theorem.

`SupportedOutside V a` is a condition on a family of values at a given
test. `SupportedOutside.finite` proves finiteness of its support by
injecting into the image of `EellOutside V`, assuming
`EllipticFinitenessStatement`, admissibility and `DenseInertiaOutside`.
There is no finiteness assumption on the whole adelic index set.

`full` assigns the additional value \(b\) to the omitted class. Assuming
relevance and ellipticity of the principal datum in the quasisplit case,
`full_hasSum` extends a proper sum by zero and adds a single term there.
`weighted_hasSum` uses `Setting.iota` with its rational value cast to
\(\mathbb C\). If the coefficient of the omitted class is one, it gives
\[
 \sum_{c\in\mathcal E_{\rm ell}(G)} \iota(G,c)\,\mathrm{full}(a,b)(c)
 = z + \epsilon(G)b
\]
whenever the proper weighted sum has value \(z\). The unit coefficient,
support condition and dimension comparisons are hypotheses here.
