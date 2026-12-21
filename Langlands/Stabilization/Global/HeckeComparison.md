# Stable Hecke components and comparison at a fixed radius

`HeckeComparisonStatement` gives the argument of Arthur, *The Endoscopic Classification of Representations*, §3.3, Lemma 3.3.1(a)–(b) and (3.3.8)–(3.3.10), pp. 141–143. It is conditional on stabilization at the radius under consideration. The statement works with the actual spaces of adelic tests in `HeckeStage` and allows general transfer systems. The identification of the distributions, orbital maps, elliptic data and coefficients for a particular group is a separate application.

The corresponding unitary result is Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv:1206.0882v5, Lemma 4.3.2 and Remark 4.3.3, pp. 92–93. The correspondence is as follows.

| Arthur | Mok v5 |
| --- | --- |
| Stable decomposition (3.3.5) | (4.3.7) |
| Comparison (3.3.6) | (4.3.8) |
| Stable fibre sum (3.3.9) and regrouped comparison (3.3.10) | (4.3.9) and (4.3.10) for the given ambient class |

In v5, 4.3.1 is the example about the parameter bijection. For the Memoirs edition, the citation to the comparison is also Lemma 4.3.2 in [*The Hodge conjecture and arithmetic quotients of complex balls*, Appendix A.1.5, (A.7)–(A.8), reference 59](https://archive.ymsc.tsinghua.edu.cn/pacm_download/117/6812-11511_2016_Article_136.pdf#page=106). The unitary application retains the embedding as part of the endoscopic datum, so two embeddings with the same auxiliary group may give different fibres.

## Induction for the stable forms

`StableReduction X L` is an inductive condition on a linear form $L$. In the quasisplit application $L=S_{\mathrm{disc},t}$ and the single induction step takes the following inputs.

* The Trace Formula programme supplies the expansion `ExpandsAt` of $I=I_{\mathrm{disc},t}$ at the admissible levels.
* Ordinary stabilization supplies stability of $L$ and the total identity (3.2.3) with the self term moved to the left. Precisely, `B.Total (I - L) L'` expresses $I-L$ as the endoscopic sum of the forms $L'_e$ for the proper data.
* The Endoscopy programme supplies `Spherical` on the stable orbital quotient and the transfer and support properties `B.Admissible`.
* Each $L'_e$ has a reduction of the same kind. An empty set of proper data starts the induction. The inductive definition requires a well-founded construction and does not assume Hecke components for any stable form.

The first conclusion is `StableExpansion L P A` for some level and class expansions. The mathematical construction subtracts the expansion of the proper sum from that of $I$ at each level. Both transform by the same spherical characters. The difference has uniform finite support at each Hecke bound. Stability of the total form and the action on the stable quotient allow the components to be separated by interpolation on a finite set of labels. Passing to a common level then gives stability of each class component.

## Fibres and comparison

For any map $q$ from the compatible classes, `regroup` pushes a family of coefficients forward by summation over fibres. `component q A c` is the resulting linear form at $c$. The second conclusion, `Grouped`, gives the formula for each fibre including empty fibres, preservation of the total and of uniform finiteness, and preservation of stability when present. Applied on an auxiliary group with $q$ composed with its transfer map, this gives the invariant and stable variants (3.3.8) and (3.3.9).

For the last conclusion $B$ now ranges over all data of the comparison. Assume the ambient level expansion, admissibility, `B.Total I L` and stable reductions for every auxiliary form. Then $I$ has a class expansion, supported on automorphic classes when its level expansion has automorphic support. For every choice of stable expansions of the auxiliary forms, the level formula (3.3.7), class formula (3.3.6) and regrouped formula (3.3.10) hold. These expansions exist by the first conclusion. Uniqueness at a common level identifies the given trace components with those of the endoscopic sum. The global identities follow by summing over fibres. In the application to a twisted group the total identity is precisely the additional stabilization input required for this step.

The statements `HeckeLevelsStatement`, `HeckeDescentStatement`, `HeckeTermStatement` and `HeckeSumStatement` are explicit premises for the exhaustion, uniqueness, transfer calculation and addition used in this argument.
