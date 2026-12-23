# Exchanging ordered endoscopic factors at a central translate

`CentralExchangeStatement` is a sufficient geometric criterion for `InducedLabels.CentralMatches` in `SinglePairStatement`. It uses the ordered endoscopic data and component representatives of AGIKMS, §§1.5–1.6, pp. 20–23 and §1.10, pp. 29–31. The criterion is a derived comparison for a parameter with only good blocks.

Fix a presentation \(q\) and let \(z\) be the all-ones vector on the good occurrences. At each \(s\) with a nonzero second coordinate of an inserted pair, `ExchangeRows` imposes two conditions.

* The group indices and twisting characters chosen at \(s+z\) agree with those at \(s\) in reverse order.
* At both representatives there are ordered cuts whose orbital integral equations realize matching on supported tests. After reversing the two stable rows at \(s\), these rows and their source rows cover the rows at \(s+z\) in the sense of `OrderedOrbits.Covers`. This includes the comparison of the measures in the rows.

Assume the table presents all keys, the parameter representations are semisimple and the bad multiset is empty. Then in the even orthogonal case \(\det(z)=0\) in \(\mathbb Z/2\). For every supported source test and matching endoscopic pair at such an \(s\), there is a matching pair at \(s+z\) for the same source test with the same endoscopic value. The criterion concerns the chosen ordered transfer data. It does not assert their existence.
