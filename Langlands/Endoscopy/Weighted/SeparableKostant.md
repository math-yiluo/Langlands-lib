# A regular toral orbit over a separably closed field

`SeparableKostantStatement` concerns a split pinned group over a separably
closed field $k$ of characteristic zero or characteristic greater than
$2h$, with $h$ given by `Ngo.coxeterBound` (zero for a torus).
Let $H$ be the image of a torus tangent with character coordinates $x$.
Suppose $x$ sends the product of the root differentials to a unit.
For any Chevalley map $\chi$ of this pinning there is exactly one $Y$ in
$$
  x_- + \mathfrak z(x_+)
$$
with $\chi(Y)=\chi(H)$ and $Y=\operatorname{Ad}(g)H$ for some $g\in G(k)$.
Uniqueness concerns the vector $Y$. The conjugating element is free to
vary by the stabilizer of $H$ on the right.

The motivation is to take $k=F^{\mathrm{sep}}$ even when $F$ is an
imperfect local field. In that case geometric conjugacy over an algebraic
closure alone would leave an extension of fields in the transporter.
This is a consequence of the slice isomorphism and smooth regular orbit
map in `Ngo.KostantSectionStatement` and `Ngo.RegularOrbitStatement`.
The discriminant criterion places $H$ in the regular open, and a nonempty
smooth fibre over a separably closed field has a rational point.
No normalization of $g$ in a big cell is asserted.

The source for the characteristic bound, slice isomorphism and homogeneous
geometric fibres is Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§§1.1–1.2, Lemmas 1.2.1 and 1.2.3, pp. 8–10,
`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.
The separably closed point assertion is a derived version.
