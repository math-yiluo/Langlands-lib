# An invariant test detecting the normalized operator sum

Arthur, p. 333, and Mok, p. 204, choose the local test at each remaining auxiliary finite place to make the operator factor nonzero. Arthur works with an invariant test space in the even orthogonal setting. Here is a derived criterion on the connected group, with averaging as in AGIKMS Remark 1.6.2. It uses the generic inducing member and heredity as in Appendix D.2, leaving the eigenvalue of the paired operator undetermined.

`InvariantInductionStatement` uses the parabolic `P` with its square root of modulus, the Weyl lift `w`, the Haar measure $\mu$, and Whittaker data $(U,\chi)$ and $(U_M,\chi_M)$ on the group and the Levi. It requires the closedness, compactness, localization, openness, geometry and smoothness hypotheses of `bruhatHeredity`. The finite family $\rho$ of irreducible admissible Levi representations has a unique generic index, with multiplicity one for the functional, and the generic class is fixed by the lift.

For each fixed index $b$ take the admissible normalized induction $Y_b$ with a finite splitting into irreducible admissible occurrences. Use the operator to the Weyl translate $R_b$ and the chosen paired equivalence $A_b$ from the translate on the Levi. Put $T_b=w.\mathrm{selfMap}(\rho_b,R_b,A_b)$ and

$$
 D(f)=\sum_b\operatorname{tr}(Y_b(f)T_b).
$$

Require $R_b$ to be surjective at the generic index. Let $c$ be a continuous involutive group automorphism preserving $\mu$, carrying $U$ to itself by the given automorphism $d$ and preserving $\chi$. This includes the identity case.

There is a Schwartz–Bruhat test $f$ with $f\circ c=f$ and `outerAverage c f = f` such that $D(f)\ne 0$. Each irreducible occurrence has character value one at $f$ if generic and zero otherwise. On every Whittaker functional of $Y_b$, composition with $T_b$ acts by $D(f)$. There is no hypothesis that $c$ fixes the individual inducing classes or that it commutes with the individual operators.

The test is for the connected sum over fixed classes. A nonzero scaling of that sum, for example by an inverse component index, is also detected. Identification with full packet occurrences in Remark D.2.2 and realization of transfers are separate questions.

## Sources

* Arthur, *The Endoscopic Classification of Representations*, Lemma 6.4.1, pp. 332–333, (6.4.3–4), `arthur-2013-endoscopic-classification`, SHA-256 `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`.
* Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv v5, Proposition 7.4.3, pp. 203–204, (7.4.7–9), `mok-1206-0882-v5`, SHA-256 `48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`.
* Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, Remark 1.6.2 and §D.2, pp. 22–23 and 181–182, `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
