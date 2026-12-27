# Simple unitary coordinates in split matrix charts

`SimpleSplitStatement` is a sufficient condition for the split-place
part of the simple projection of Mok, *Endoscopic Classification of
Representations of Quasi-Split Unitary Groups*, arXiv:1206.0882v5,
§3.1, Proposition 3.1.1(b), (3.1.9), p. 44. It supplies the analogue for
linear charts of the stabilizer calculation used by Arthur, *The
Endoscopic Classification of Representations*, §2.1, Corollary 2.1.2,
(2.1.11), pp. 61–62. The computation uses only the rational descent
criterion `SimpleRationalStatement` and matrix algebra.

## Split coordinates

Work over a field $F$. Write $D$ for the pinned inverse transpose on a
general linear block, with the identity field automorphism and the signed
antidiagonal of `glTwist`. In a split pair $(a,b)$ the two displayed
blocks are $a,D(b)$. A signed map `B` of cuts reads each target block
from the prescribed source block of the same width. With sign zero it
uses the two factors in that order. With sign one it uses $(D(b),D(a))$.
The residual block $y\in GL_r(F)$ is unchanged, allowing $r=0$.

`Displays` asks for a bijection of the block axes with the $N$ axes,
with exactly the specified entries in a block and zeros between blocks.
This bijection fixes the total size. If $g,h\in GL_N(F)$ display the
blocks before and after `transport`, they satisfy `Reorders`. This means
they admit displays with identical indexed blocks and possibly different
axis bijections. For any chain of reorderings in either direction,
including the empty chain, a single permutation matrix $P$ conjugates
$g$ to $h$ by $P g P^{-1}$.

## Application to compatible families

Let $Z$ be a local family over a nonarchimedean local field and $e$ an
elliptic coordinate. Identify the top base points with $GL_N(F)$ by a
group isomorphism. Assume `SimpleClassical.Charts` for `Reorders`.
Thus the repeated Levi charts and the pair symmetries give changes of
blocks in the indicated equivalence relation. The hypotheses also require
an ordinary top twist on points, trivial top central character, a top
identity symmetry, unit symmetry weights as specified in `Charts`, regular
projections and no irrelevant restrictions. The conclusion is
`Z.SimpleGeometry e`. The identification of the rational points and the
chart hypotheses remain inputs to this criterion.
