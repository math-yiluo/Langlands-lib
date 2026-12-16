# Symplectic conjugacy in the elliptic slice

`Langlands.Endoscopy.Real.realEllipticSliced` proves
[`RealEllipticSlicedStatement`](RealEllipticSlicedStatement.md). Write
\(a_i=a(\mathrm{some}\ i)\), and similarly for \(b\) and \(r\). If the
twisted eigenvalues of \(a\) are distinct, block-preserving symplectic
conjugacy of the diagonal actions is equivalent to a permutation \(p\) of
the ordinary planes and bits \(c_i\) satisfying
\[
 r_{p(i)}=r_i,\qquad
 a_i=\begin{cases} b_{p(i)}&c_i=0,\\ b_{p(i)}^{-1}&c_i=1.\end{cases}
\]

## Recovering the permutation

In `match_plane`, let \(e_i\) be the first coordinate vector of plane \(i\).
The conjugating linear equivalence \(g\) sends it to a nonzero vector.
Choose an axis \(k\) with \((g e_i)_k\ne 0\). The block condition puts \(k\)
in the sign block of \(i\). Intertwining gives
\[
 a_i (g e_i)_k = \operatorname{weight}(b,k) (g e_i)_k.
\]
Cancellation gives the multiplier equation, with \(p(i)\) the plane of \(k\)
and \(c_i\) recording whether \(k\) is its second axis.

`signed_match` uses the same bit to select an axis **in the source**.
By `SignedOrder.axis_value` its eigenvalue is \(b_{p(i)}\), since applying
the inversion twice cancels it. If \(p(i)=p(j)\), simplicity of the source
spectrum identifies these selected axes. Forgetting which half each lies in
gives \(i=j\). Finiteness makes \(p\) a permutation. The sign equalities and
the fixed last index put the resulting signed order in `Stabilizer r`.

## Constructing a conjugator

`liftOrder` reads output plane \(j\) from input plane \(i=p^{-1}(j)\).
It copies the coordinate pair when \(c_i=0\) and sends \((x,y)\) to
\((-y,x)\) when \(c_i=1\). The inverse reads plane \(p(i)\) and undoes
the latter change by \((u,v)\mapsto(v,-u)\). Both inverse identities and
linearity follow by checking the two values of the bit.

`conjugate_of_match` reindexes the alternating sum by \(p\). For a reversed
plane the summand becomes \((-y)u-x(-v)=xv-yu\), so every plane preserves
the form. Each output coordinate uses only the two input axes of the same
sign, hence it vanishes on a coordinate vector from the other block.
Finally the reversal interchanges the two diagonal weights, exactly as
required by the multiplier equation. This direction needs no simplicity.
Neither argument requires a nonempty sign block or constrains the last
multipliers. For \(m=0\) the permutation and the alternating sum are empty.

## Relation to the elliptic comparison

The motivation is the even orthogonal setting of
[Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, Appendix E.1, pp. 195–197](https://arxiv.org/abs/2410.13504v3)
(`agikms-2410-13504-v3-pdf`) and the Weyl orbit criterion in the proof of
[Kaletha–Mezo, Lemma 6.10.1, p. 73](https://arxiv.org/abs/2605.06922v1)
(`kaletha-mezo-2605-06922-v1-pdf`). The argument above derives the complex
conjugacy criterion in the two symplectic blocks of the coordinate model.
Identifying the model with a given endoscopic datum and proving the
character identity are separate questions.
