# Smooth duality for the specified second adjunctions

`Connected.RationalSmoothExchangeStatement` identifies the natural
Jacquet map in two exchanges. Let $G$ be connected reductive over a
nonarchimedean local field. Work on finite-length smooth complex
representations of the rational points of $G$ and of the standard Levi
specified by the split torus, generic cocharacter and subset of simple roots.
Write $i,j$ for standard and opposite normalized induction, $s,r$ for
standard and opposite normalized Jacquet restriction, and $V,W$ for the
respective smooth dualities on the group and Levi. Composition is written
right to left.

The first adjunctions are $b:s\dashv i$ and $b':r\dashv j$. Fix exactly
$a:i\dashv r$ and $a':j\dashv s$ given by `Finite.second` and
`Finite.oppositeSecond` in `Connected.FiniteAdjunction`. Take $p:iW\simeq Vi$
and $q:jW\simeq Vj$ inverse to the integral induction comparisons.
Then the two mates
$$
  \operatorname{secondToFirst}(b,a,p),\qquad
  \operatorname{firstToSecond}(a',b',q)
$$
are both equal to `Finite.jacquetDual`, the map $z:sV\simeq Wr$.
Thus the unit and counit of $a$ correspond to the counit and unit of $b$
using $p,z$, and those of $b'$ to those of $a'$ using $q,z$. The other
two directions use the respective mates $rV\simeq Ws$ of $p$ and $q$.
The statement includes the four component equations `Exchanges` for each
orientation. It gives no equality between the latter two maps $rV\simeq Ws$.

## Origin

The identity follows from the construction of the two second adjunctions
by restriction across the smooth anti-equivalences. It makes the smooth
dual part of the mate computations explicit in the connected case.
See Cheng–Kaletha, *The Aubert and Bernstein involutions for disconnected
groups*, `cheng-kaletha-2607-10660-v1`,
`Cheng-Kaletha--The Aubert and Bernstein involutions for disconnected groups--2026.pdf`,
folder SHA-256 `9894e267e32987bc2be0464b3fb1352ee163640ea3d9f6cb74d2898d2675ecea`,
PDF SHA-256 `4de66d85603dd8067815598b34f7d12ba3eef8fca6a8c120605c298e23b82d99`,
§2.6 pp. 12–14 and proof of Proposition 3.8.3 pp. 42–44. The adjunction
convention agrees with Bernstein, *Second adjointness for representations
of reductive p-adic groups*, `bernstein-1987-second-adjointness`,
SHA-256 `03ce91362900d4832bfeac2ee2448f6c0e193b5deebd301f35c25c5f2542f863`,
§§0.1–0.2, pp. 1–2.
