# A transporter-independent compact mass

For the comparison in Waldspurger, *À propos du lemme fondamental pondéré tordu*, §4.4, pp. 144–146, one can express the index ratio of a covering chart entirely in the quotient by the covering image. The following computation derives that expression.

Let \(q\) have kernel \(j(H)\), containing every commutator in \(G\). Let \(T\) be the original closed stabilizer, \(U\) its largest compact subgroup, \(K\) the compact open level and \(J=j^{-1}(K)\) a compact open level on the cover. Set \(P=q(K)\) and \(M=q(U)\). Then `StabilizerUnits.intrinsic` identifies the ratio of the refined and original indices with
\[
\operatorname{projectedMass}(P,M)
   =\frac{[P:P\cap M]}{[M:P\cap M]}.
\]
Here the refined index counts distinct covering unit orbits with multiplicity equal to the covering stabilizer index. This gives the compact volume in the situation of `ClassChart.NormalizedAt.mass`.

Conjugation by the transporter acts trivially after projection. Consequently \(E\), the projected integral stabilizer at the transporter, lies in both \(P\) and \(M\). The numerator is \([P:E]n\) by `UnitPieces.card_projected`, and the denominator is \(n[M:E]\) by `StabilizerUnits.original_factor`, where \(n\) is the covering stabilizer index. The latter product is positive since the original integral stabilizer is open in a compact subgroup. `projectedMass_of_level` cancels \(n[P\cap M:E]\). The resulting expression uses neither the transporter nor a choice of measure on the quotient.
