# Individual transfers over stable semisimple classes

The proof of Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 1, III.7.4(ii), pp. 404–405, uses linearity twice. First one
passes to a single Levi datum. Then one takes a stable distribution over a
single stable semisimple class. The same argument in III.7.5, p. 405, uses a
system of functions $B$.

`StableFibres` records the geometric inputs for the second step on a stable
target $Y$. The parameter $Q$ has values in a zero-dimensional Hausdorff
space. It is invariant under rational conjugation downstairs and satisfies
the regular compatibility upstairs built into `StableParameter`. The Jordan
hypothesis makes it constant on removal of the commuting unipotent part.
Equality of its values on semisimple points is geometric conjugacy. At each
value the data include rational orbit representatives for the semisimple set
and unipotent representatives in their centralizers. Thus the semisimple set
at a value is empty or a stable class. `over` uses `stableOver` on this set,
so support is read below the auxiliary central projection.

For a family `E` of Levi transfers, `E.Fibres` assigns such parameters to its
targets. `fibreSpan` sums the images of `over` by transposes of the individual
test transfers. `onFibres` compares the individual weighted integral of
II.1.12 with the invariant weighted integral of the transfer. The distinction
between the individual and descended integrals is relevant even when the
transfer vanishes.

`expands` abbreviates the equisingular expansion hypothesis of II.2.10 for
the two comparison rows. `FibreDevelopments` asks for a `CentralPair` over
some source support for each nonzero transfer from one fibre. This includes
the expansions of the two rows and the nonmaximal comparison as in
`CentralComparison`. It does not assert a prescribed matching of supports
or identify the tensors with specific endoscopic coefficients.

`atSystem` fixes $B$ in the two rows of II.1.16(ii). For induction,
`SystemDomain.assertion` asks for that identity for all systems on each
selected family. `SystemDomain.rows` selects individual specializations of
those families. This allows the system on an intermediate Levi term to be
specified as part of the specialization.
