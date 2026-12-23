# The finite projected comparison at the selected component

`CriticalFiniteStatement` specializes `FiniteWeakStatement` to the restricted field of `CriticalDomain.comparisons`. It uses `CriticalOriginStatement` with `WeakGlobalizationStatement`, `StandardRowStatement` and `PacketSignsStatement`. The two components of the conclusion record the ranks and the finite comparison at the unique index selected by the packet row. Membership in the comparison domain and presentation of the packet must be verified for the given local system.

For each such row the index \(y\) is fixed **before** choosing either the local models or the matching tests. `CriticalRow.FiniteAt` uses the following inputs.

- The real packet system on the residual presentation, a bijection of archimedean indices with infinite places and the local trace models on their allowed tests. For each compatible Levi embedding and translation of the summation range taking \(y\) to zero, the real models must localize through that translation.
- The fixed Levi classes with their admissible inductions and paired maps, together with `FiniteLocal.Selection`. The lift of the word is in the identity subgroup by `CriticalRow.connected`. At auxiliary finite places, the covering or contained model must realize the source at \(y\).
- The two classical packets realizing the ordered factors, their product data and charts, and the matching relation. At the distinguished place `SourceAt` and `ProjectedAt` use a common map at \(y\), with transfer multiplier one. No local realization at another candidate origin is needed.

The operator sum uses `P.haar` on the identity subgroup. The ordered character product has unit weights and the product of the two packet measures. The table operator on extensions equals that sum on outer averages and is nonzero on some such test. A single nonzero scalar gives proportionality on `projectedMatch` and the table relation on supported matching tests at the component shifted by `sArthur`. Existence of a match for each source test gives uniqueness of the projected scalar. Its value is left undetermined.

This is a derived application of the restricted comparison of Arthur §6.4 and Mok §7.4 in the connected setting of AGIKMS D.2.2. It does not prove global production or the local realization hypotheses.

## Sources

- `arthur-2013-endoscopic-classification`, SHA-256 `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`, Assumption 5.4.1 and §6.4, pp. 330–332.
- `mok-1206-0882-v5`, SHA-256 `48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`, Assumption 6.4.1 and §7.4, pp. 201–204, Proposition 7.4.1 and Remark 7.4.2.
- `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`, Appendix D, pp. 180–182, D.2.2.
