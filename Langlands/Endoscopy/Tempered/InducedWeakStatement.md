# Weak proportionality for fixed normalized inductions

`Langlands.Endoscopy.Tempered.InducedWeakStatement` is a conditional specialization of the restricted comparison to the distributions used in `ConnectedRemovalStatement`. The local operators are those of `GenericIntertwining.Models`. The statement ends before scalar removal.

## Local data and conclusion

Work on connected groups of local points $G,H$ with Haar measures $\mu,\nu$. Fix a parabolic $P$, a lift $w$ normalizing its Levi, a finite Levi character family $\rho$ and a finite endoscopic character family $\sigma$. Use the normalized induction `P.ind`, with the projection of the given decomposition and the half modulus `P.half`. Sum over the full set `FixedClass` of indices $b$ for which $w\pi_b\simeq\pi_b$, where $\pi_b=\rho_b$. For each such $b$ fix an intertwiner $R_b:I_P(\pi_b)\to I_P(w\pi_b)$ and an equivalence $A_b:w\pi_b\to\pi_b$. The operator `w.selfMap` is $I_P(A_b) R_b$. With $a$ the given endoscopic weights, the two distributions are

$$
  O(f)=\sum_b \operatorname{tr}\big(I_P(A_b)R_b\, I_P(\pi_b,f)\big),\qquad
  S(g)=\sum_j a_j\Theta_{\sigma_j}(g).
$$

The tests are Schwartz–Bruhat functions. For the fixed matching relation and positive integers $n,m$, the conclusion is a single $e\ne 0$ such that on every matching pair

$$
   m^{-1} S(g)= e n^{-1} O(f),\qquad S(g)=(m e n^{-1}) O(f).
$$

These are `Proportional` for the scaled distributions and for the original two distributions. With $n=m=1$ the latter supplies exactly the weak premise for connected scalar removal. With ambient component indices as in Remark D.2.2, $n=[G_{\rm amb}:G]$ and $m=[H_{\rm amb}:H]$ are kept separate. The formula scales each **whole** sum. The tests and the Weyl lift remain on the identity component. Identifying the full packet sums with the chosen families, including multiplicities and outer averaging in Remark 1.6.2, requires additional work.

## Assumptions and application

* The Levi Whittaker datum uses the subgroup and character in `HeredityGeometry` for the chosen datum on $G$. The closure, compactness, localization and smoothness hypotheses are those for Bruhat heredity. Exactly one member of the Levi family is generic, its space of Whittaker functionals has dimension one, and it is fixed by $w$.
* The fixed inductions are admissible with finite irreducible splittings. Surjectivity of $R_b$ is required only for the generic inducing member. There is no hypothesis prescribing the scalar on a generic summand.
* `RestrictedComparison` supplies the summed identity, simultaneous product formulas, transfer and detection by the auxiliary operator distributions for the chosen component. Its distinguished `LocalPair` there is exactly `indexedPair` of the indicated relation, measures and distributions. Independence is reduced to `RealizesLevi` (every tuple of local tests gives the same component values on some archimedean test), local trace independence and coverage of distinct evaluation characters as in `LeviIsolationStatement`.

For Appendix D one must realize these hypotheses for the parameter and pair $(s,u)$ in question, take the normalized intertwiner and include the extension pairing exactly once in $A_b$, use the weight $\langle 1,\sigma_j\rangle$, and use transfer with the same Whittaker normalization and synchronized measures. The parameter, the construction of the normalized operators, and a geometric transfer theorem are not part of the abstract data. No same-degree packet identification is assumed. The global input and its range are described in `RestrictedComparisonStatement`.

## Sources

* Arthur, *The Endoscopic Classification of Representations*, Lemma 6.4.1, pp. 332–333, (6.4.3–4), `arthur-2013-endoscopic-classification`, SHA-256 `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`.
* Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv v5, Proposition 7.4.3, pp. 203–204, (7.4.7–9), `mok-1206-0882-v5`, SHA-256 `48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`.
* Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, §§D.2 and D.4, pp. 181–182 and 188–189, `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
