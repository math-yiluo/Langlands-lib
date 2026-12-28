# The ordinary relative transfer factor on two exponential pairs

`ExponentialRelativeFactorStatement` gives a local comparison for the transfer used in AGIKMS Appendix D.3–D.4. The group side is the relative factor of Langlands–Shelstad §3.7 on an inner form. The Lie algebra side uses the convention in `OrdinaryContext.RelativeValue`, with the discriminants kept separate.

Work over a nonarchimedean local field $F$ of characteristic zero, with a normed ultrametric algebraic closure $K$. Fix connected reductive groups $G,S,H$, an ordinary context $C$ and group factor data $B$. The latter use the pinnings, inner twist, cochain and cocharacter lattice identification of $C$ and require compatibility of the images of the endoscopic element as in `GroupFactors.compatible`.

* `B.Small` at a torus coordinate means there are auxiliary choices for the given torus inclusions and embedding which specialize there as in `B.Specializes`. With continuous $F\to K$, a valid quasi-split choice with `ToralAuxiliary` gives this condition throughout a neighborhood of zero in its torus Lie algebra. The neighborhood may depend on the choice.
* Let $(y,x),(y',x')$ have diagrams $d,d'$ and exponentials $(h,g),(h',g')$. Assume `B.Small` on both diagram coordinates. Suppose $v$ is a relative Lie value on $d,d'$ and every relative value on any diagrams for **these same two pairs** equals $v$. Then `B.Relative` holds at $(h,g;h',g')$ with value

  $$
  v\,\frac{D_G(x)/D_H(y)}{D_G(x')/D_H(y')}.
  $$

Here $D$ denotes `lieDiscriminantFactor`. The group absolute value is residue-normalized. The conclusion exhibits admissible choices for this value. Independence of Lie values and existence of auxiliary data at the required tori remain hypotheses.
