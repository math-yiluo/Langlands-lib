# Generation from parabolic contraction

The [proper comparison theorem](ProperComparison.md) needs finite generation for the induced representations in one positive presentation. This file gives a geometric sufficient condition for the normalized inductions of [Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, §1.10](https://arxiv.org/abs/2410.13504v3). The argument is derived from [fixed-vector detection in smooth induction](InductionLevel.md).

Write $P$ for the inducing subgroup and $\pi$ for the representation of the Levi coordinate group. `ParabolicModel.Contracting` uses subgroups $N,L,X$ of the ambient group. It requires $N,L\subseteq P$, normalization of $N$ by $L$, trivial projection of $N$, and arbitrarily small compact open subgroups with Iwahori contraction for $(N,L,X)$. The contracting element may vary. `of_opposite` obtains the last condition from the Library's two-sided contraction basis for a fixed element.

`small` restricts these neighborhoods to any subgroup, in particular $L$ for `InductionBasis` and $P$ for the following character argument. Given a smooth character of $P$, choose a compact open subgroup $K$ whose intersection with $P$ lies in its kernel. For each $n\in N$, the exhaustion property places $g^sng^{-s}$ in $K$ for some power of the contracting element $g\in L$. The conjugate lies in $P$ and has the same character value as $n$. Thus the character is trivial on $N$. This applies to the normalizing character without any extra hypothesis on its restriction.

Inflation along the continuous split projection preserves smoothness and irreducibility, as does twisting by the normalizing character. The resulting representation of $P$ is trivial on $N$. `Contracting.finite` therefore applies the fixed-vector theorem to any such induction that is admissible and semisimple.

For an operator table, `finite_of_contraction` uses `inducing_simple` and `inducing_admissible` for the external tensor of the block and residual representations. Admissibility of the induction is included in the table. Unitarizability gives semisimplicity by `admissibleUnitarySemisimplicity`.

Consequently `ProperComparison.of_contraction` constructs a common unitary packet for the given transfer data using contraction in a single positive presentation. It retains the principal and supported comparisons, the action laws and unitarizability in each positive presentation, and signed pairs for the full even orthogonal group. The other presentations use the common identity character expansion.
