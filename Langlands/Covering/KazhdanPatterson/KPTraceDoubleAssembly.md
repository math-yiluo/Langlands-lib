# Reduction to local matching at real places

`KPTraceCoverData.AdmitsDoubleMatch` requires, at one infinite place of a
double cover, that the degree-two linear powers admit a corresponding family
satisfying `DoubleMatchAt`. This quantifies over all radii, Haar measures on
the real and complex matrix groups, both local centres and the local cover,
and characters satisfying `ArchPowerCharacters`. At a complex place this
follows from `exists_doubleMatchAt_complex`.

`exists_doubleMatchedPowers_of_real` assumes this condition at the real
places. Choose Haar measures on the matrix groups and local covers. The
spherical source supplies radii by `exists_doubleLinearPowers`. The global
character hypotheses imply the local ones, so one can choose a family at
each infinite place for these radii. Extend both families by zero at the
finite places. `coverPowers_of_compact` supplies the cover product measure,
scale and smoothing. The individual input properties give the local tests,
linear smoothness and the convolution condition. The linear tensor realizes
the smooth kernel by definition. At every odd index the local identities
assemble by `kpTraceInfiniteMatch.of_even`, using the reciprocal sign family.

Finally `kpTraceArchPowers_of_real` deduces `KPTraceArchPowersStatement`
**conditionally** on `AdmitsDoubleMatch` for all real places in degree two
and the ranks of the assertion. In the presence of a real place the primitive
root hypothesis forces degree one or two. Use the degree-one existence theorem
or the preceding assembly respectively. With no real places use the totally
complex existence theorem.
