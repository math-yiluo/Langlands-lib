# Descent to the norm-one torus

`ProductTorusDescent` gives a local character construction for the orthogonal
planes in `ProductGlobalization`. The motivation is the diagonal sign group
in Arthur, *The Endoscopic Classification of Representations. Orthogonal
and Symplectic Groups*, §6.3, pp. 328–329, in the proof of Lemma 6.3.2
(`arthur-2013-endoscopic-classification`, SHA-256
`a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`).
There the parity of the number of real places handles the diagonal sign
for repeated real data. With a distinguished real weight and an independent
common auxiliary weight it is useful to allow a prescribed finite value at
$-1$. The following construction is an elementary local variant.

## Character descent

A `Plane` supplies a field involution $\sigma$ on $E$ and a nonzero $b$
with $\sigma b=-b$. Write $T=\{z\in E^\times:z\sigma z=1\}$. The map
`ratio` sends $y$ to $y/\sigma y$. Its kernel consists of the fixed units.
A section `lift` takes $z$ to $1+z$ off $-1$ and to $b$ at $-1$.
Indeed $z\sigma(1+z)=1+z$ and $b/\sigma b=-1$.

Suppose $E$ is a topological field with closed points and $2\ne 0$.
The section is continuous at the identity by agreement with $1+z$ in a
neighbourhood of $1$. For a continuous complex character $\psi$ of $E^\times$
trivial on the fixed units, `lift_eval` uses the kernel computation to show
that evaluating on any lift gives the same answer. This proves multiplicativity
of `descend`. Continuity follows at the identity by composition and then
everywhere by the group law. `descend_ratio` and `unique` characterize the
descent by its pullback along `ratio`.

## Twisting by a character of the base

`Plane.Norm` specifies an injection $i:F^\times\to E^\times$ with the fixed
units as image and a continuous multiplicative $N$ with
$i(Ny)=y\sigma y$. Thus $N(i(x))=x^2$. For a continuous $\chi$ on $F^\times$
with $\chi^2=1$, `Norm.twist` descends $\chi\circ N$. Its square is trivial
and `twist_minus_one` computes its value at $-1$ as $\chi(Nb)$. In particular
the criterion for changing the sign is an evaluation on the norm of one
anti-invariant element. The results take the field and norm data as inputs.
No claim of an automorphic realization or of a local transfer identity is
part of this construction.
