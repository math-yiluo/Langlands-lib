# From standard data to the weak local identity

The theorem `globalizedWeak` proves `GlobalizedWeakStatement`. The standard row
supplies the tagging of the packet classes and the raw sign vector. The
globalization of the image supplies the summed identity and the coverage of the
residual dual. The local model calculations supply the local inputs. With these,
`localizedWeak` (`LocalizedWeakStatement`) gives the index and one nonzero scalar
for the local pair and the packet table.

1. **Standard row.** `standardRow` (`StandardRowStatement`) gives three facts:
   the parameter is tempered; in the even orthogonal case the image is special;
   and there is a tagging `J₀` of the packet classes by the blocks of the row,
   with a raw sign vector `a₀` whose projection lies in the selected summation
   range (`Signs.InSum`) and whose value at each tagged class is the collapse
   of `P.p.component P.z` at that class. The trace identity for the full
   representation is not used.
2. **Globalization and the summed identity.** `weakGlobalization` supplies the
   assembled image and the finite tests. Its family result, applied to the
   seed equality, the image rules and the family coordinates, gives the tests
   `Spectrum.Tests` that the summed hypothesis needs. The summed hypothesis
   then gives `D.comparison.Summed`.
3. **Sign comparison and coverage.** Apply the component result of
   `weakGlobalization` with the same residual presentation `M` on both sides.
   The pattern gives `Signs.Comparison`, and the real packets of `Treal` cover
   the residual dual. The private lemma `covers_reindex` precomposes the
   selected members with the bijection `τ` from the archimedean places of `D`
   to the infinite places of the field. It carries the sum of pullbacks across
   that bijection with `Fintype.sum_equiv`.
4. **Real traces.** Take the trace data `RealInduction.traces Rreal`. The
   zero test shows that each space of allowed tests is nonempty.
   `realLeviSeparation` gives the linear independence of the traces at each
   place: the weight of every constituent is the value of an additive
   character at the origin, so it is nonzero, and it is constant on outer
   orbits because the pairing is.
5. **Applying `localizedWeak`.** Let `i` be an index at which the coordinates
   `C` of both the normalizer lift and the semisimple lift lie in the packet
   class of `P.p.component P.z` (`Signs.AtPacket`). The local hypothesis of
   the statement at `J₀` and `i` gives the three local inputs of
   `localizedWeak`:
   - at the distinguished place, the second part of `transportedAction`
     (`TransportedActionStatement`), applied to the realization `SourceAt`
     and to the ordered tensor evaluation and matching map `TargetAt`, gives
     `MatchedAt`;
   - at each auxiliary place, the same theorem applied to the source
     realization alone gives `BlocksAt` for a table place with local detection;
   - at the real places, for every admissible Levi translation,
     `realLeviExpansion` turns the supplied localizations into the expansion of
     the matrix traces.

   `localizedWeak` then returns an index `i` whose component reads as
   `Q.project a₀` and for which `P.WeakWith (D.distinguished.pair i)` holds.
   That is, there is one `e ≠ 0` with `stable h = e * op f` for the matching
   tests of the local pair and with the same relation between the endoscopic
   value and the packet-table value on supported matching tests. Together with
   the tagging `J₀` and the collapse property of `a₀` from step 1, this is the
   conclusion of the statement.

## Dependencies

Beyond the statement, the proof uses `standardRow`, `weakGlobalization`,
`WeakGlobalization.realLeviSeparation`, `WeakGlobalization.realLeviExpansion`,
`transportedAction` and `localizedWeak`, from the modules it imports. A scan of
the constants reached by the type and value of `globalizedWeak` finds no
statement of final stabilization in the same degree, of the target local
intertwining relation or its co-tempered case, or of generic scalar removal.
The statements `FixesGenericOfWhittakerStatement` and
`GenericCoefficientStatement` are reached only through `localizedWeak`. There
local detection uses them for the nonvanishing of the operator sum after
rescaling by a nonzero Whittaker eigenvalue, and it does not conclude that the
scalar is one. The scalar obtained here is the nonzero scalar of weak
proportionality, before generic scalar removal in AGIKMS Appendix D.
