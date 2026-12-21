# Nonsplit traces parametrize the strongly regular elliptic classes of SL₂

Let $F$ be a number field. In the indexing of Kottwitz (1986),
§6.1, p. 381, and (9.6.1), p. 394, keep the strongly regular
elliptic stable classes that contain a rational point. In the split
group $\mathrm{SL}_2$ these are exactly the geometric classes of
matrices with irreducible characteristic polynomial over $F$.

`StrongIndexStatement` asserts that, for any quadratic presentations
and any corresponding [trace index](TraceIndex.md) `I`, there is an
equivalence
$$
\{t\in F\mid t^2-4\text{ is nonsquare in }F\}
   \ \simeq\ \texttt{StrongClass}\ F\ (\texttt{group}\ F)
$$
with geometric class map `I.cl`. On the right,
[`StrongRepresentative`](../RegularTransfer.md) requires that the
full schematic centralizer be the given elliptic maximal torus.
The equivalence concerns stable classes. The rational conjugacy
classes over one trace are described [separately](Determinant.md).

For every choice of maximal torus and simply connected derived cover
of $\mathrm{SL}_2$, the derived group is simply connected and the
projection from the preimage torus is an isomorphism. Moreover, if a
strong representative has the geometric class of a regular norm-one
element of a presented quadratic field $E$, its torus is isomorphic
over $F$ to that norm-one torus as a commutative group scheme. Its
Kottwitz group has order two. These assertions apply also to the
representative selected by `StrongClass.rep`.

The description derives from the Cartan subgroups in
Labesse–Langlands (1979), §2, pp. 728–729 and the stable classes in
§5, pp. 755–756. The nonsplit trace gives two inverse norm-one points
and either point has [the required centralizer](Realization.md).
Conversely, an element of a torus is semisimple. A repeated eigenvalue
would make it central, while two distinct rational eigenvalues give
a split diagonal centralizer and violate ellipticity. Finally, two
rational matrices of the same nonsplit trace are conjugate by a
rational general linear matrix. Its conjugation identifies their
centralizers over $F$, allowing the [dual calculation](Dual.md) for
the quadratic torus to apply to either representative.

## Sources

* Labesse and Langlands, *L-indistinguishability for SL(2)*,
  `labesse-langlands-1979-l-indistinguishability-sl2`,
  `fa8caeff1c665eda645902d9c60c682347b141700a73d5f033c5fd0bb956745c`,
  §2, pp. 728–729, and §5, pp. 755–756, before (5.7) and (5.9).
* Kottwitz, *Stable trace formula: elliptic singular terms*,
  `kottwitz-1986-elliptic-singular-terms`,
  `149834aeeb299d6c591b89fbe0cb26e6b188a2a0cd04fcebfca8a8d925e0a538`,
  §6.1, p. 381, and §9.6, p. 394, (9.6.1).
