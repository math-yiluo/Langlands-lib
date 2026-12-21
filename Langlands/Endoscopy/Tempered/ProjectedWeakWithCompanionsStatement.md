# Weak proportionality on projected connected tests with companion rows

`ProjectedWeakWithCompanionsStatement` gives the weak comparison of Arthur §6.4 and Mok §7.4 in the connected setting of AGIKMS Appendix D.2. It derives one nonzero scalar on the packet table and computes the corresponding scalar for a selection of paired operators and the ordered tensor products of two classical packets. It is conditional on the following global, local and orbital data.

## Global comparison

The local hypotheses and conclusion are those of [`ProjectedWeakStatement`](ProjectedWeakStatement.md). The global hypotheses also allow the companion of a doubled pair.

Fix a presented packet-table row `P`, a word with lift in the identity component, a standard model and a pattern of signs as in `GlobalizedWeakStatement`. Use its simple globalizations, finite and infinite places, coordinates, simultaneous family with `Inputs`, auxiliary detections and real localizations. The component has to belong to the plus group in the special case, with `Reflects` in the regular regime. Given assembly and the finite and spectral tests, assume the global pair data of `Signs.ArthurCase` or `Signs.MokCase` in `CriticalSumStatement`, including the two separate product formulas on the same global test and the earlier global identities. These data must cover the indicated range, including the exceptional components.

Alternatively the globalized row can itself be the companion of a doubled pair. In this case the regime is `symplecticDouble`. Use the companion terms `Cv`, with their own common test and the full component range. For Arthur, `ArthurCompanion` uses `Cv.Generic` and `ArthurTerms` on this side of the pair, as in the discussion of (4.5.11) on p. 331. For Mok, `MokCompanion` uses `MokTerms` with `odd2 1` and `locV` from the doubled pair. The tag domain is empty since the single opposite-type block in (7.4.2) contributes no orthogonal factor. This uses the companion vanishing in Proposition 6.4.5. The separate exceptional expansion in the proof of Proposition 5.7.4 covers case (2) with at least two blocks.

## Connected source and product

Use the restricted Haar measure on the identity subgroup, assumed locally compact and nonarchimedean. Fix a parabolic there and a lift stabilizing it, an inducing family and the normalized inductions $Y_d$ indexed by fixed Levi classes. They must be admissible. For each class compose the specified intertwining map to the induction of the Weyl translate with the specified Levi identification back. Write $O$ for the sum of traces with these paired operators. Assume the averaging automorphism is involutive and give `SourceSelection` as in `ProjectedSourceStatement` with common positive count $n$ per selected tag. This includes either the resolution of restricted inductions or the data on sections for the two cosets. The actual normalizations and equivariances are data for this application.

On the target use `ProjectedProductStatement` with two `Generic.TableChart`s and the identifications at the chosen base Whittaker data. Write $S$ for the distribution of the actual external tensor products with product Haar measure and with unit coefficients. The two target index divisors are included in `productForm`. On independently averaged inputs the fibre formulas account for both, without a common multiplicity assumption on all the restricted constituents of either full packet.

## Matching and result

Let $f^+$ be the outer average on the source, and $h^+$ the independent averages of `projectPair` on the product. For a relation $M$ on the input tests, `projectedMatch` consists of the pairs $(f^+,h^+)$ with $M(f,h)$. Fix a nonzero $u_0$. At each required distinguished localization take a common source realization `SourceAt` and target data `ProjectedAt`. In a single target chart $\delta$, all smooth tests must be realized and the distribution must be `productForm` after extension by zero. Two conditions concern the orbital sums.

* For an ordered pure match with the extended source test, the transfer sum at the source realization equals the stable orbital sum on the restricted product test pulled back by $\delta$.
* If $M(f,u_0 h)$, the transfer sum at the same source realization equals the stable orbital sum on $h^+\circ\beta^{-1}\circ\delta$, with $\beta$ the chart from the two connected packets.

With $q$ the source index, there exists $e\ne0$ giving the original packet-table identity on every supported test and every match at the component shifted by the Arthur element. The stable value equals $e$ times the paired operator value there. For all $(x,y)$ in `projectedMatch` one has
\[
  S(y) = u_0\bigl(e\, n/q\bigr)\,O(x),\qquad u_0\bigl(e\, n/q\bigr)\ne 0.
\]
The result is before scalar removal. In particular, the matching relation must be supplied for the intended application, and the assertion on its projected pairs does not extend it to arbitrary smooth tests.

## Sources

* Arthur, *The Endoscopic Classification of Representations*, §6.4, pp. 330–333, (6.4.1–4) and Lemma 6.4.1, `arthur-2013-endoscopic-classification`, SHA-256 `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`.
* Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv v5, Propositions 5.7.4 and 6.4.5 and §7.4, pp. 202–204, (7.4.4–9), Propositions 7.4.1 and 7.4.3 and Remark 7.4.2, `mok-1206-0882-v5`, SHA-256 `48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`.
* Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, §§1.5–1.6 and Appendix D.2, pp. 181–182, especially Remark D.2.2, `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
