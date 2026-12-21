# The critical identities on a simultaneous family

`CriticalSumStatement` gives the summed comparison of the weak globalization argument from the earlier identities and vanishing inputs of `ArthurSummedStatement` and `MokSummedStatement`. Fix the sign presentation $A$, regime $c$, simultaneous family $D$ indexed by `Signs.X A c` and `D.Inputs` for local transfer, archimedean comparison and the spherical tests.

## Terms and indices

For a global pair with `ComponentTerms` $C$, `PureAt` requires a global test for each simultaneous test, a component map on the summation range and the two separate product formulas of `PureTerms`. The component attached to $i$ must agree with the prescribed map on every raw sign vector projecting to $i$. In particular the operator and endoscopic products use the same global test and the same component. Each product includes the extra finite places, with the matched transfers for the endoscopic product. There is no hypothesis comparing the values of the two products at each component.

For `ArthurTerms`, take the determinant homomorphism from raw bits onto the global component group, written additively, with kernel the scalar sign relations of the presentation. The raw bits already obey the determinant condition when imposed. In the regular case require that the component is elliptic exactly when its determinant bits are one at every double plane. `PureAt` uses this homomorphism.

For `MokTerms`, label the active factors with the prescribed parities as in `MokSignsStatement`. Use `PureAt` for the determinant signs projected modulo the central sign and sent to the global components by the localization of the pair. `MokRegular` also specifies that the first $q$ labels enumerate exactly the doubled constituents.

## Global inputs

Use either `ArthurCase` or `MokCase`. Each takes the relevant pair with its identities and vanishing inputs, together with the identifications just described for its main component terms. The parameters of the pair must be supplied for the application. In particular the hypotheses on the pure products and their coordinates do not by themselves construct a global parameter or identify its degree.

* For Arthur the regular branch uses `EllipticPair` for $r>1$ or `DoubledPair` with the companion data for $q=r=1$. These incorporate the spectral identities of Lemmas 5.2.1–5.2.2 and the inputs for Lemmas 5.4.3–5.4.4. Both exceptional regimes use `ExceptionalPair` from the expansion and vanishing in §4.5. In this branch require `Generic` explicitly to remove the character and the shift in (4.5.16).
* For Mok case (1) use `EllipticPair q r` for $1\le q\le r$ and $r>1$, or `DoubledPair` for $q=r=1$. The latter includes the companion. The `symplecticDouble` branch uses `ExceptionalPair (odd2 r)` for $r\ge2$ and the `orthogonalTriple` branch uses `ExceptionalPair (odd3 r)` for $r\ge1$. Here the relevant identities are (6.2.2), (6.2.10) with the supplementary vanishing inputs, and (5.7.23) from the exceptional comparison. The pair hypotheses include genericity.

## Conclusion

For every simultaneous test $z$, the following single sum vanishes, with the stable term first.

$$
  \sum_{i\in X}\left(D.\mathrm{endoscopic}(i,z.\mathrm{tgt}(i),z.\mathrm{extra})
   - D.\mathrm{operator}(i,z.\mathrm{src},z.\mathrm{extra})\right)=0.
$$

Here $X$ consists of the simultaneous reflections in the regular case and all components in the exceptional cases. This is `D.comparison.Summed`, in the order of Arthur (6.4.2) and Mok (7.4.5)–(7.4.6). The exceptional range follows the full sums of Arthur (4.5.16) and Mok (5.7.23), with the range distinction of Remark 7.4.2. Nonemptiness of the range over a prescribed packet component is a separate part of the weak comparison.

## Sources

* Arthur, *The Endoscopic Classification of Representations*, §4.2 (4.2.4–5), §4.5 (4.5.16) §§5.2 and 5.4 (Lemmas 5.2.1–2 and 5.4.3–4) and §6.4, pp. 330–333 (6.4.1–4), `arthur-2013-endoscopic-classification`, SHA-256 `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`.
* Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv v5, §§5.1–5.2 (5.1.12), (5.2.3–8), §5.7 (5.7.23) §§6.2 and 6.4 (Propositions 6.2.1–2 and 6.4.4–5) and §7.4, pp. 202–204 (7.4.5–6) and Remark 7.4.2, `mok-1206-0882-v5`, SHA-256 `48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`.
