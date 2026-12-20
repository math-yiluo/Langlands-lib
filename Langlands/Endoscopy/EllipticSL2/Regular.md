# Centralizers and eigenvalues of elliptic norm-one matrices

`Langlands.Endoscopy.EllipticSL2.RegularStatement` states two calculations
for [the norm-one embedding](Matrix.md). The source for the field case is
T. Kaletha, *Lectures on the Stable Trace Formula with Emphasis on SL₂*,
§2.2, pp. 52–54, particularly (2.2.1) on p. 53, and Example 3.37, p. 74
(`singapore-endoscopy-beyond-2024`, PDF pp. 65–67 and 87, SHA-256
`4ecb5b7137ac4cb5ed7d544e3801c69232653837252c2787a475e8cf70096951`).

Let $R$ be a commutative ring, $d\in R$, $A=R[\eta]/(\eta^2-d)$ and
$z=a+b\eta\in A^\times$ of norm one. Suppose $b$ is a unit in $R$.
The first assertion identifies the matrices commuting with
$M_d(z)=\left(\begin{smallmatrix}a&b\\db&a\end{smallmatrix}\right)$.
Each is $M_d(w)$ for a unique $w\in A$, and conversely. In
$\mathrm{GL}_2(R)$ the parameter is a unique unit, and in
$\mathrm{SL}_2(R)$ a unique norm-one unit. This test-ring formulation
comes from equating entries in the commutation equation and cancelling
$b$. The hypothesis persists along every ring map, so it applies after
any scalar extension from a field where $b\ne 0$. The assertion does not
classify singular elements or make a smoothness claim over general rings.

In the second assertion $F$ has characteristic zero and $d$ is nonsquare.
Put $E=F(\eta)$. One $g\in\mathrm{SL}_2(E)$ must satisfy

$$
 g^{-1} M_d(z) g = \operatorname{diag}(z,z^{-1})
 \qquad(z\in E^1)
$$

after entrywise scalar extension. This order of the two eigenvalues
agrees with the first column $(1,\eta)^t$ of the matrix in Example 3.37.
The statement specifies the identity for every $z$ without prescribing a
particular $g$. It also requires $b\ne0$ precisely when the eigenvalues
are distinct, and in that case $\det(M_d(z)-xI)\ne0$ for every $x\in F$.
This last formula expresses ellipticity in the eigenvalue convention of
§2.2. The module states the calculations and contains no proof of them.
