# Lifting the abelian quotient using a Frobenius polynomial

`Langlands.AbelianScheme.finiteFieldQuasiLift` proves
[`FiniteFieldQuasiLiftStatement`](FiniteFieldQuasiLift.md). Let \(k\)
be a finite field of cardinality \(Q\). Suppose \(q:P\to A\) is a flat
surjective homomorphism locally of finite presentation from a commutative
group scheme to an abelian variety over \(k\), with affine kernel \(R\).
We construct a homomorphism \(a:A\to P\) over \(k\) with
\(q\circ a=[N]_A\) for some \(N>0\).

For a commutative group scheme \(G\) over \(k\), let \(F_G\) denote the
\(Q\)-power scheme Frobenius. The key is to choose a single polynomial
in Frobenius that vanishes on \(R\) and admits a right inverse up to a
positive multiple on \(A\).

## Inverting the Frobenius difference on the abelian variety

Fix any \(m>0\). Let \(p\) be the minimal polynomial of Frobenius in the
rational Frobenius algebra of \(A\). By
`isWeilNumber_of_aeval_frobeniusMinimalPolynomial`, every complex root
\(z\) of \(p\) has Weil weight one for \(Q\). Thus \(z^m\) has weight one
for \(Q^m\), while \(Q^m\) itself has weight two for that cardinality.
Since \(Q^m>1\), uniqueness of the weight rules out \(z^m=Q^m\).
Hence \(p\) and \(X^m-Q^m\) are coprime over \(\mathbb Q\).

Choose \(U,V\in\mathbb Q[X]\) with
\[
  Up+(X^m-Q^m)V=1.
\]
The inclusion of the Frobenius algebra in \(\operatorname{End}^0(A)\)
carries the identity \(p(F_A)=0\) into the rational endomorphism ring.
Evaluating the Bézout identity there gives the right inverse \(x=V(F_A)\)
of \(F_A^m-[Q^m]_A\).

By `Rationalization.exists_integral_multiple` some nonzero integer \(t\)
makes \(tx\) the image of an integral endomorphism \(f\). The map to
rational endomorphisms is injective. Indeed, equality after rationalization
implies equality after multiplying by a common nonzero integer, which we
can cancel by freeness of the integral Hom group (`homFiniteFreeField`).
Consequently \((F_A^m-[Q^m]_A)\circ f=[t]_A\). Taking
\(b=\operatorname{sgn}(t)f\) and \(n=|t|\) gives
\[
  (F_A^m-[Q^m]_A)\circ b=[n]_A,\qquad n>0.
\]
`FiniteFieldQuasiLift.abelian_inverse` gives this equality of group-scheme
homomorphisms using `hom_fieldFrobenius_pow` to identify the iterate
with `CommGroupScheme.cardinalFrobenius`.

## Choosing the iterate and descending to the quotient

The kernel \(R\) is locally of finite type over \(k\) by pulling \(q\)
back along the identity section of \(A\). Since \(R\) is affine,
[`affineFrobeniusPeriod`](../GroupScheme/AffineFrobeniusPeriodProof.md)
gives \(e\ge 0\) and \(m>0\) with
\([Q^e]_R\circ F_R^m=[Q^{m+e}]_R\). Thus the natural endomorphism
\[
  D_G=[Q^e]_G\circ(F_G^m-[Q^m]_G)
\]
satisfies \(D_R=0\). Naturality for the kernel inclusion \(i:R\to P\)
gives \(D_P\circ i=i\circ D_R=0\). By
[`FppfHomDescent.existsUnique_hom`](../GroupScheme/FppfHomDescent.md),
there is a homomorphism \(d:A\to P\) with \(d\circ q=D_P\). Now
\[
  (q\circ d)\circ q=q\circ D_P=D_A\circ q.
\]
The underlying fppf map \(q\) is an epimorphism, so \(q\circ d=D_A\).

Use \(b,n\) from `abelian_inverse` for this same \(m\). Then
\(a=d\circ b\) satisfies
\[
  q\circ a=D_A\circ b=[Q^e]_A\circ[n]_A=[Q^e n]_A.
\]
This gives the positive multiplier \(N=Q^e n\) and the required
factorization. The witness `F` in the statement is the entire iterate
\(F_P^m\).

## Relation to Ngô's quasi-lift

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Proposition 7.5.3,
pp. 123–124, proves existence for the canonical Chevalley sequence of a
smooth connected commutative algebraic group using extension groups.
The Frobenius argument above applies to the given quotient without
smoothness or connectedness assumptions on its affine kernel. The second
assertion of the proposition, uniqueness of the Galois-equivariant
splitting on rational Tate modules, lies outside this theorem.

Source `ngo-2010-fundamental-lemma-published`, *Publ. Math. IHÉS* **111**
(2010), [published edition](https://doi.org/10.1007/s10240-010-0026-7),
SHA-256 `63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.
