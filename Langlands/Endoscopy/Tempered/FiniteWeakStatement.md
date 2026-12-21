# Common weak scalar at a finite place

`FiniteWeakStatement` specializes the weak comparison to the finite local geometries and the transfer normalization used before the scalar calculation of AGIKMS Appendix D.2. It relates the following distributions.

* $O$ is the sum of the traces on the specified admissible inductions indexed by fixed Levi classes. The operator for each class is the self-map formed from the supplied intertwiner and Levi identification. The measure is the restriction of the packet-table Haar measure.
* $S$ is the character sum with unit weights on the ordered external tensor products of the two classical packets. Its measure is the product of the specified measures.

## Inputs

Fix the presented packet-table row, the word with lift in the identity subgroup, its standard model and the signs and component coordinates of `ProjectedWeakWithCompanionsStatement`. Use the corresponding simple globalization with the simultaneous family, its input identities, the finite and spectral tests entering the critical comparison, and the localizations of the real packets on the stated residual component coordinates. The critical pair hypothesis allows Arthur or Mok, including the companion of a doubled pair on the full component set. It calls for the preceding global identities and separate term realizations on the same tests. The special case requires the plus component and the regular regime requires reflection of the component data.

At the distinguished place use `FiniteLocal.Selection` for the given paired maps. This asks for the geometric and orbit data of `FiniteSelectionStatement`. At each auxiliary finite place take a covering or contained parabolic model and a source realization. The distinguished `SourceAt` and `ProjectedAt` must use the same source test map. The latter specifies the product chart and the two orbital transfer conditions of `ProjectedWeakWithCompanionsStatement` with multiplier one. In particular the matching relation $M$ on the input tests, the chart identifications and the normalizations of all operators are inputs.

## Result

Write $f^+$ for the average of $f$ by the given involution and $h^+$ for the two independent averages on the product. The packet-table operator on the extension by zero of $f$ is $O(f^+)$ for every $f$. This value is nonzero for some $f$. The ambient index cancels with the orbit count, including in the even orthogonal case of Remark D.2.2.

There is a single $e\ne 0$ with
\[
    S(h^+) = e O(f^+) \quad\text{whenever } M(f,h).
\]
For every full test satisfying the support condition at the word component shifted by the Arthur element, the packet-table endoscopic value on every matching pair of factor tests is the same $e$ times the packet-table operator value. If every input $f$ has a match, the projected identity determines $e$ uniquely. The assertion leaves its value undetermined and is conditional on the indicated globalization, geometry and matching data.

This is a derived formulation of the comparison before scalar removal. It combines the finite detection and selection results with the critical comparison, retaining the detecting test for uniqueness.

## Sources

* Arthur, *The Endoscopic Classification of Representations*, §6.4, pp. 330–333, (6.4.1–4) and Lemma 6.4.1, `arthur-2013-endoscopic-classification`, SHA-256 `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`.
* Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv v5, Propositions 5.7.4 and 6.4.5 and §7.4, pp. 202–204, (7.4.4–9), Propositions 7.4.1 and 7.4.3 and Remark 7.4.2, `mok-1206-0882-v5`, SHA-256 `48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`.
* Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, §§1.5–1.6 and Appendix D.2, pp. 181–182, especially Remark D.2.2, `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
