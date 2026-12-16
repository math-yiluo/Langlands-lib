# The linear local Picard group through finite unit groups

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS **111**
(2010), §3.6.3, printed p. 46: for \(G=\mathrm{GL}_r\) the dimension of the local
Picard group \(P_{\bar v}(J_a)\) equals Serre's invariant
\[
  \delta_{\bar v}(a)=\dim P_{\bar v}(J_a)=\dim_k(B^\flat/B).
\]
By §3.6.2 the neutral component of \(P_{\bar v}(J_a)\) has group of points
\((B^\flat)^\times/B^\times\). This file states the algebraic part of the
dimension count: \((B^\flat)^\times/B^\times\) is a quotient of the unit
groups of two finite algebras, whose lengths differ by \(\delta\).

## Statement

`Langlands.Ngo.LinearSpringer.DimensionLengthStatement` asserts, for every
field \(k\) and every monic \(P\) over \(\mathcal O=k[[t]]\) of positive degree
whose image over \(k((t))\) (`genericPolynomial P`) is separable:

1. there is \(N\) with \(t^NB^\flat\subseteq B\), that is, every element of
   `powerIdeal P N` lies in the range of `orderToNormalization P hP`;
2. for every such \(N\), with \(Q=B^\flat/t^NB^\flat\)
   (`truncatedNormalization P N`) and \(\bar B\subseteq Q\) the image of \(B\)
   (`truncatedOrder P hP N`):
   - \(Q\) has finite length over \(\mathcal O\) (`IsFiniteLength`);
   - \(\ell_{\mathcal O}(Q)=\ell_{\mathcal O}(\bar B)+\delta\), with
     `Module.length` in \(\mathbb N\cup\{\infty\}\) and \(\delta\) = `delta P hP`
     of `Langlands.Ngo.LinearSpringer.SpectralOrder`;
   - reduction modulo \(t^NB^\flat\) maps \((B^\flat)^\times\) onto
     \(Q^\times\);
   - a unit \(u\) of \(B^\flat\) reduces to (the image of) a unit of
     \(\bar B\) if and only if \(u\) is the image of a unit of \(B\) under
     `orderToNormalization P hP`.

The last two items say that reduction induces an isomorphism
\[
  (B^\flat)^\times/B^\times\;\xrightarrow{\ \sim\ }\;Q^\times/\bar B^\times,
\]
by the first isomorphism theorem applied to
\((B^\flat)^\times\to Q^\times\to Q^\times/\bar B^\times\). They are stated in
this elementary form so that no quotient group appears in the statement.

## Relation to the dimension

The ring \(\mathcal O\) has residue field \(k\), so for a module of finite
length its length over \(\mathcal O\) is its dimension over \(k\). The unit
group of a finite \(k\)-algebra \(A\) is the group of \(k\)-points of the
algebraic group \(R_{A/k}\mathbb G_m\), which is open in the affine space of
\(A\) and so has dimension \(\dim_kA\). Hence the quotient \(Q^\times/\bar
B^\times\) is the group of points of an algebraic group of dimension
\(\ell(Q)-\ell(\bar B)=\delta\). This geometric step, and the identification
with the neutral component of \(P_{\bar v}(J_a)\) as a group scheme, are not
stated in this file. By Ngô §3.6.1 the points of the local Picard group form
\(E^\times/B^\times\), and by §3.6.2 those of its neutral component form the
subgroup \((B^\flat)^\times/B^\times\).

## Mathematical justification

The quotient \(B^\flat/B\) is finitely generated and torsion over \(\mathcal
O\), since \(B^\flat\) is finite over \(\mathcal O\) when the generic fibre is
separable and both rings span \(E\) over \(k((t))\). So it has finite length
and is killed by some \(t^N\), which gives item 1. Fix such \(N\). Then \(Q\)
is finitely generated over \(\mathcal O/t^N\) and has finite length. Since
\(t^NB^\flat\subseteq B\), the quotient \(Q/\bar B\) is \(B^\flat/B\), whose
length is \(\delta\); additivity of length gives the length formula. If
\(N=0\) then \(Q=0\) and the last two items are immediate, as \(B=B^\flat\).
If \(N>0\), \(t\) lies in every maximal ideal of \(B^\flat\), which is integral
over the local ring \(\mathcal O\). So if \(xy\equiv 1\) modulo \(t^NB^\flat\)
then \(xy\) is a unit, and units lift. Finally, if \(\bar u\) and
\(\bar u^{-1}\) lie in \(\bar B\), then \(u\) and \(u^{-1}\) lie in
\(B+t^NB^\flat=B\). Since \(B\to B^\flat\) is injective, \(u\) comes from a
unit of \(B\). The converse is clear.

This file states the result and does not prove it.
