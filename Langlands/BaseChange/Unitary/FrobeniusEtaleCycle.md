# Cycle coordinates of an unramified cyclic algebra with Frobenius wrap

Let \(F\) be a nonarchimedean local field of characteristic zero, \(L=\prod_i B_i\) a
finite product of finite unramified field extensions of \(F\)
(`UnramifiedEtaleCoordinates F`), and \(\sigma\) a generator of a cyclic
\(F\)-algebra structure of degree \(d\) on \(L\). Write \(\breve F\) for the fraction
field of the completed maximal unramified integers and \(\mathrm{Fr}\) for arithmetic
Frobenius on it (`fractionArithmeticFrobenius F`).

In the base change of R. E. Kottwitz, *Base change for unit elements of Hecke
algebras*, Compositio Math. 60 (1986), §§1 and 4, printed pp. 240–244 and 249–250
(`kottwitz-1986-base-change-unit-elements`), the generator of the Galois group acts,
after extension of scalars to \(\breve F\), as a cyclic shift of coordinates whose
last step is Frobenius. This file finds such coordinates for \(L\): the cycle
coordinates of `exists_cyclicCoordinates` wrap around through some automorphism
\(\psi\) of a component field \(B_i\), which need not be the Frobenius; passing to a
suitable generating power \(\sigma^{j'}\) of the Galois group makes the wrap the
Frobenius automorphism of \(B_i\).

## Statements

- `FrobeniusFieldEmbedding.fieldMap_pow`: for a Frobenius embedding \(T\) of \(B\)
  intertwining \(c\) with \(\mathrm{Fr}\), \(T(c^r x)=\mathrm{Fr}^r(T x)\).
- `FrobeniusFieldEmbedding.pow_eq_one`: for a Frobenius embedding of level \(m\),
  \(c^m=1\).
- `UnramifiedEtaleCoordinates.exists_frobeniusCycle`: if \(\sigma\) generates the
  cyclic algebra \(L\) of degree \(d\), there are a component index \(i\), natural
  numbers \(k,f,j'\), an \(F\)-algebra automorphism \(c_B\) of \(B_i\), a
  `FrobeniusFieldEmbedding F (B i) f` \(T\) for \(c_B\), and an \(F\)-algebra
  isomorphism \(c:L\cong B_i^{k+1}\) such that
  - \((k+1)f=d\) and \(\gcd(j',d)=1\);
  - \(T\) is the canonical map on the integers of \(F\)
    (`completedBaseIntegerMap F`);
  - \(c(x)_r=\bigl((\sigma^{j'})^r x\bigr)_i\);
  - \(c(\sigma^{j'}x)_r=c(x)_{r+1}\) for \(r<k\), and
    \(c(\sigma^{j'}x)_k=c_B(c(x)_0)\).

  Composing with \(T\), the maps \(x\mapsto T(c(x)_r)\) send \(\sigma^{j'}\) to the
  shift of coordinates whose last step is \(\mathrm{Fr}\).

## Proofs

`fieldMap_pow` is an induction on \(r\) from `FrobeniusFieldEmbedding.map_frobenius`.
For `pow_eq_one`, \(T(x)\) lies in the image of \(T\), which is the fixed field of
\(\mathrm{Fr}^m\), so \(T(c^m x)=\mathrm{Fr}^m(Tx)=Tx\); \(T\) is injective, being a
topological embedding.

For `exists_frobeniusCycle`, choose an index \(i\) and apply
`exists_cyclicCoordinates` to the projection \(L\to B_i\): this gives \(k\), \(f\),
coordinates \(c_0:L\cong B_i^{k+1}\) for \(\sigma\) and a wrap automorphism \(\psi\)
generating the cyclic algebra \(B_i\) of degree \(f\); in particular
\([B_i:F]=f>0\). The component \(B_i\) is unramified over \(F\) with continuous
structure map (`continuous_componentAlgebraMap`), so
`exists_linearFrobeniusFieldEmbedding` gives a generator \(c_B\) of the
automorphisms of \(B_i\) over \(F\) and an \(F\)-compatible Frobenius embedding
\(T\) of level \(f\). Then \(\psi=c_B^e\) for some \(e\). By `pow_eq_one`,
\(c_B^f=1\), and \(f\), the order of \(\psi=c_B^e\), divides the order of \(c_B\);
hence \(c_B\) has order \(f\), and \(\gcd(e,f)=1\) by the formula
\(\operatorname{ord}(c_B^e)=f/\gcd(f,e)\) (`orderOf_pow'`; the case \(e=0\) forces
\(f=1\)). As \(f\mid d\), the reduction map \((\mathbb Z/d)^\times\to(\mathbb
Z/f)^\times\) is surjective (`ZMod.unitsMap_surjective`); lifting the inverse of \(e\)
gives \(j'\) prime to \(d\) with \(ej'\equiv1\pmod f\), so \(\psi^{j'}=c_B^{ej'}=c_B\).
Finally `exists_cyclicCoordinates_pow` turns \(c_0\) into coordinates \(c\) for
\(\sigma^{j'}\) with the same \(k\) and wrap \(\psi^{j'}=c_B\).
