# Reduction of germ comparison to a stable semisimple fibre

Work over a nonarchimedean local field of characteristic zero with a source Levi $M$ in $X$ and source and ambient germ centres $D,U$. Assume `PairedGermExpansion` for the endoscopic and invariant weighted integrals with top terms $g^{\mathcal E}$ and $g$. Take `StableFibres` and compatible maps $d_i$ of parameters (`FibreGermMap`) for the Levi data of the comparison. Write $\tau_i$ for dual transfer.

For datum $i$, the filter $K_i$ requires support near the full inverse image of the centre value of $D$ and in the inverse image of `equisingularValues L D`. Let $a_i$ be `endoscopicWeighted` applied to the family $h_{ij}$ of ambient target maps, using the centre index of the Levi datum. Assume the individual formula
$$
  a_i(\delta)=g^{\mathcal E}(\tau_i\delta)
  \qquad\text{eventually on } K_i.
$$
This formula is a hypothesis about the **endoscopic** representative. The comparison to be made is with the **invariant** representative.

`IndividualFibreAgreement` requires that at each value $c$ above the centre, for all sufficiently close allowed values $b$, one has
$$
   a_i(\delta)=g(\tau_i\delta)
   \qquad\text{for all }\delta\in B_i.\mathrm{over}(b).
$$
The latter space is the stable geometric space over the semisimple fibre of $b$. `IndividualGermComparisonStatement` gives three conclusions.

1. Agreement on these fibres for all $i$ is equivalent to the displayed invariant comparison eventually on each $K_i$.
2. This agreement implies `EndoscopicGermIdentity`. On sufficiently near source distributions in `equisingularSupport L`, the two top terms agree and the common value is supported over the ambient centre.
3. Conversely, the source identity implies agreement on the fibres if each $\tau_i$ tends from $K_i$ to the indicated source filter.

Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1, III.8.5, p. 421, reduce the comparison to one datum and one stable class using linearity and the support choice of II.2.6, pp. 269–270, (5)–(7). The statement gives this reduction with separate neighbourhoods at the values above the centre, plus a conditional converse. It applies to the comparison of the top terms in Arthur, *A stable trace formula III*, §3, pp. 30–31, (3.3). The geometric proofs for the individual fibres, including descent to smaller groups, are separate from this implication.
