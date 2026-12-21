# Compact quotient for a unitary grading

`Langlands.Endoscopy.UnitaryRegular.UnitaryGradedCompactStatement` gives the
compactness needed for the unitary nilpotent orbital integrals in the setting
of [AGIKMS v3](https://arxiv.org/abs/2410.13504v3), Appendix D.4, pp. 188–189.
It is a derived geometric assertion about flags.

Fix a nonarchimedean local field $F$ of characteristic zero and a nonsquare
$a\in F^\times$. Use $E=F[\sqrt a]$ with the spectral norm. For $n\ge0$
let $G$ be the quasi-split unitary group `groupOf (conjugation a) n` of the
signed antidiagonal form. For $h$ in its rational matrix Lie algebra, assume
the integer eigenspaces $W_i$ of $h$ on $E^n$ span independently. There is
a subgroup $P$ of $G$ consisting precisely of matrices carrying each
$\sum_{i\ge j} W_i$ into itself. Its left quotient $P\backslash G$ is compact.
