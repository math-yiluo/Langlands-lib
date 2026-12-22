# Uniform bounds from interpolation on a single inducing block

`Langlands.Endoscopy.Archimedean.CompactTransfer.CompactInterpolationStatement` gives an induction criterion for the two uniform comparisons in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, IV.3.4 (1)–(2), pp. 461–462. It includes descent to the stable projection as in IV.2.9, p. 456. The source is `moeglin-waldspurger-2016-twisted-stabilization-1`, SHA-256 `2caeb9f86b89c55698bddaae60350c5dc69407bf9b694284302d0dbc90206f9d`.

The induction is derived from P. Delorme and P. Mezo, *A twisted invariant Paley-Wiener theorem for real reductive groups*, Duke Math. J. 144 (2008), §7, Theorem 3, Proposition 4 and (7.10)–(7.11), printed pp. 364–367 (`delorme-mezo-2008-twisted-invariant-paley-wiener`, SHA-256 `4c3bf26dba14a7e3fe4ea3aa63b3a231708b6f2e674744b7a5b7813f5e51062b`).

## The interpolation hypotheses

`Tests.leftPart` and `Tests.rightPart` are the sums of compact isotypic components in the two regular actions. `Tests.bounded` requires membership in both sums for the same finite set. In `Interpolation A D` the coordinates of $D$ are grouped by discrete inducing data $\delta$. In §7 these coordinates include the auxiliary indices $r,H,\chi$ and the continuous inducing parameter. The hypotheses abstract the following properties.

* The partial order on inducing data has finite principal lower sets.
* Each compact type $\tau$ detects only a finite set `occurs` of inducing data. If the left types of a test lie in $\Omega$ and its transform is nonzero at a coordinate of $\delta$, then $\delta$ belongs to that set for some $\tau\in\Omega$.
* Each $\delta$ has finite sets `lowest` and `right`. For every left type in `lowest` at $\delta$, all inducing data detected by that type lie below or equal to $\delta$.
* `lift` matches the transform of a given test on **one** block $\delta$ by a test in the prescribed left and right sums. It leaves the other coordinates unspecified. This is the part of Proposition 4 used in (7.11), with the correcting functions summed over the lowest types. The sets on the two sides allow for the change of compact type under the twist and the convention for right translation.

The conclusion gives an explicit common compact bound for a finite inducing support $s$,

$$
 \bigcup_{\delta\in s}\ \bigcup_{\eta\leq\delta}
 \bigl(\mathrm{lowest}(\eta)\cup\mathrm{right}(\eta)\bigr).
$$

Every test whose transform is supported in $s$ can be replaced by one with this bound and the same transform. The statement also gives the forward bound in the sense of `Spectrum.TypeComparison`.

## Changes of coordinates and stable classes

`SupportLink D S` allows a different set of spectral labels for the elliptic coordinates. It specifies a relation finite in both directions such that every nonzero coordinate requires a related nonzero coordinate in the other description. Under this hypothesis the two uniform comparisons pass from $D$ to $S$.

For descent from ordinary tests to stable classes, a finite-fibre map $q$ sends stable labels to ordinary labels. Each stable evaluation vanishes if every ordinary evaluation at its specified label vanishes. This holds for a projection selecting the stable basis elements with their original labels. The statement assumes ordinary truncation and both ordinary comparisons. It concludes the comparisons for the stable transform, using existence of a representative with bounded compact types.

The criterion applies only with the indicated inputs. It assumes the single-block interpolation, the occurrence and order properties and, for the change of coordinates, the support relation. It does not assert that the setup of Delorme–Mezo directly includes every twist by $\omega$ or auxiliary central character of IV.3.4.
