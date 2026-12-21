# Adjoint orbits of a quasi-split unitary group

For a nonsquare $a\in F^\times$ over a nonarchimedean local field of
characteristic zero, use $E=F[\sqrt a]$ with its spectral norm. The group is
`QuasiSplitUnitary.groupOf` for the conjugation of $E/F$ and the signed
antidiagonal $J$ of size $n$. The lemma `unitary_mem` writes the isometry
equation as $g^*Jg=J$. The action `unitaryAdjoint` is conjugation on
`UnitaryRegular.lieSpace`, the rational space $X^*J+JX=0$.

`UnitaryOrbitStatement` assumes a locally compact second countable group
with the Borel measurable structure. For every $X$ it gives right invariance
of every Haar measure on the stabilizer equipped with its Borel structure
when locally compact. For nilpotent $X$ it also gives `OrbitModulus` with
exponent the $F$-rank of $Y\mapsto XY-YX$ on the rational Lie algebra.
In particular, for $t\in F^\times$ there is a conjugator taking $X$ to
$t^2X$ whose conjugation acts on the stabilizer and group with ratio of
Haar characters equal to the additive scaling factor of $t$ raised to
that rank.

These auxiliary measure calculations support the orbital germ analysis
of the generic packet argument in AGIKMS D.1.2 and D.3 for the unitary
coordinates of Appendices A.3 and D.5.
