# Localization of the ordered pure products

`PureLocalizationStatement` gives the localization needed to apply `ComponentTerms.SummedOn` to a simultaneous family. The mathematical input is the product formula on each side of the global comparison, as in Arthur (4.2.4)–(4.2.5) and the corresponding formulas in Mok. These are separate factorizations of the two global terms. They impose no equality between the terms.

Fix a sign presentation $A$, regime $c$ and simultaneous family $D$ indexed by $X=\{x\in A.S:\mathrm{InSum}(A,c,x)\}$. Require `D.Inputs`, which includes the archimedean comparison and the prescribed matched spherical units. For global `ComponentTerms` $C$ and a finite set $T\subset C.S$ specify an equivalence $\alpha:A.S\simeq C.S$ carrying the summation condition to membership in $T$ in both directions. The intended range is the elliptic subset for the regular regime and the whole component group for the other two regimes. Fix a global test $g(z)$ for each simultaneous test $z$, common to all components.

`D.PureTerms` asks that for each $z$ and $i\in X$ there be a simultaneous test $z'$ with the same source tuple as $z$ such that

* the value of $C.\mathrm{op}$ at $\alpha(i)$ on $g(z)$ is the product of the local operator traces on the source of $z'$, and
* the value of $C.\mathrm{endo}$ at the same component on $g(z)$ is the product of the local stable values on the matching target for $i$ in $z'$.

Both products include the distinguished place, retained auxiliary places, archimedean places and every place of the extra finite set of $z'$. Thus one may use the original presentation or choose another transfer and finite set appropriate to the factorization. These hypotheses require proof for the actual global linear forms.

The conclusion supplies `C.Localization T D.comparison` on the original simultaneous tests, with component map induced by $\alpha$ and test map $g$. This statement neither assumes nor gives a vanishing sum. For generic $C$ the localization is the input to the summed comparison on $T$ in Arthur (6.4.2) or Mok (7.4.5)–(7.4.6), with the exceptional ranges of Arthur (4.5.16) and Mok (5.7.23).

## Sources

* Arthur, *The Endoscopic Classification of Representations*, §4.2 (4.2.4–5), §4.5 (4.5.16) and §6.4, pp. 330–333 (6.4.1–4), `arthur-2013-endoscopic-classification`, SHA-256 `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`.
* Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv v5, §§5.1–5.2 (5.1.12), (5.2.3–8), §5.7 (5.7.23) and §7.4, pp. 202–204 (7.4.5–6) and Remark 7.4.2, `mok-1206-0882-v5`, SHA-256 `48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`.
