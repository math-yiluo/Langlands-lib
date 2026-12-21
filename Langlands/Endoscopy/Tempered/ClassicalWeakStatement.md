# Weak proportionality for the selected fixed Levi classes

`ClassicalWeakStatement` specializes the comparison of Arthur §6.4 and Mok §7.4 to the distributions used for scalar removal in AGIKMS Appendix D.2. It gives a sufficient set of hypotheses for a fixed tempered row and global family. In particular one must still construct the global input, the local models and the identifications with the chosen packets in a given application.

## Data

Take the presented packet row of `GlobalizedWeakStatement`, the relative Weyl element with lift in the identity subgroup, the local detection data and the standard row. Use the same simple globalizations, image and place data, signs, coordinates, simultaneous family and real models as there. Assume `Inputs`. Given assembly and the finite and spectral tests, require the pair data and component identifications of `Signs.ArthurCase` or `Signs.MokCase` in `CriticalSumStatement`. These include the earlier global identities and the factorizations of the two terms separately. The exceptional families require the full component range. Keep the tag compatibility, packet restrictions, realizations `SourceAt` and `TargetAt` with the same source map, auxiliary detection and real localization of `GlobalizedWeakStatement`.

On the identity subgroup with the restricted Haar measure take a parabolic and a lift stabilizing it. The chosen Levi family $\rho$ gives the indices $d$ of fixed classes for this lift. Let $Y_d$ be their admissible normalized inductions. Use specified intertwining maps $R_d$ to the inductions of the conjugates and equivalences $A_d$ back on the Levi. The resulting paired self-maps are $T_d$. The choice of the normalized maps and their compatibility with the row are part of the data for the application. This statement does not determine a Whittaker normalization from the classes alone.

Use the ambient implementation and measure preservation of the averaging automorphism. Require a `BlockResolution` from the restricted occurrences and their paired operator to the $Y_d,T_d$ with the same positive number $n$ of occurrences per tag. On the target use a connected family $\sigma$ with weights $w$ and Haar measure $\nu$. In each required distinguished realization, ask for a map of target tests giving `StableBlocks` with grouped coefficients $m w_j$, for a fixed positive integer $m$. Fix a nonzero multiplier $u_0$. Whenever $f$ matches $u_0 h$ in the connected relation, the images of $f$ and $h$ under the test maps must match at the distinguished place. This convention records any rescaling in the passage from the local target tests to the connected relation. For unchanged matching take $u_0=1$.

## Identity

Let $O$ be the sum of the intertwined traces on the $Y_d$ and $S$ the weighted sum of the characters of $\sigma$. Let $q$ be the source index and $q'$ the product of the two ordered target indices as in `SelectedTraceStatement`. Each even orthogonal factor contributes two, the other kinds one. Put $a=n/q$ and $b=m/q'$. There is one $e\ne 0$ such that every matching pair $(f,h)$ satisfies

$$
  b S(h) = u_0 e a O(f),\qquad S(h) = u_0 (b^{-1}ea) O(f).
$$

The scalar on the unscaled distributions is also nonzero. The original scalar $e$ works on all supported packet-table tests and their matches, with the endoscopic argument shifted by $s_\psi$. The two scalars are kept separate because the passage to selected classes includes the change of tests, the indices and the multiplicities.

## Sources

* Arthur, *The Endoscopic Classification of Representations*, §6.4, pp. 330–333, (6.4.1–4) and Lemma 6.4.1, `arthur-2013-endoscopic-classification`, SHA-256 `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`.
* Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv v5, §7.4, pp. 202–204, (7.4.4–9), Propositions 7.4.1 and 7.4.3 and Remark 7.4.2, `mok-1206-0882-v5`, SHA-256 `48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`.
* Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, §§1.5–1.6 and Appendix D.2, pp. 181–182, especially Remark D.2.2, `agikms-2410-13504-v3-pdf`, SHA-256 `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
