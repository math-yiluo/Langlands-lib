# Finite Tate denominators in flat coordinates

`KPFiniteTwistedTateDenominatorsStatement` identifies the inverse Tate factors
of a finite Hecke component in the Hilbert completion and of its local
absolute-value twist. For the global character \(\chi|\cdot|^z\), the two
factors are \(1-\operatorname{coeff}_v(\chi,z)\) and
\(1-\operatorname{coeff}_v(\chi,z+1)\), where `HeckeEulerProduct.coeff`
is zero for ramified components. The proof transports each factor to the
finite completion and applies `finiteTateFactor_mul_normPower` to move the
norm twist into the spectral parameter.

`kpFinitePlaceFlatTwist_rootCharacter` supplies the character comparison for
the power roots of the Kazhdan–Patterson cover. Agreement of the local and
adelic central characters persists after twisting by the finite height
parameters. Evaluation on the power coroot then identifies the local root
character with the finite component of
\(\chi|\cdot|^{n(\nu_i-\nu_j)}\).

When \(|\chi(x)|=|x|^\beta\) on ideles and
\(\beta+\operatorname{Re}z>0\), the twisted component has norm less than
one on the uniformizer. The Euler coefficient also has norm less than one,
so its reciprocal Euler factor \(1-\operatorname{coeff}_v(\chi,z)\)
is nonzero.
