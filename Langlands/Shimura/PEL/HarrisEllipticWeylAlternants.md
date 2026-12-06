# Alternation over the Harris Weyl cosets

For the signature with a unique negative coordinate at a distinguished place,
the subgroup `harrisSignatureWeylSubgroup` fixes that coordinate. The
equivalence `harrisWeylCosetDecomposition` writes a family \(p\) of
permutations uniquely as \(k s_i\), with \(k\) in the signature subgroup and
\(s_i\) the transposition of \(i\) with the negative coordinate at the
distinguished place. The other places of \(s_i\) are the identity. The
preimage of the negative coordinate under \(p\) determines \(i\), and then
\(k=p s_i^{-1}\).

`harrisEllipticWeylAlternants` uses this equivalence to reindex a finite
alternating sum over the full permutation group. The sign of \(k s_i\) is the
product of the two signs, so each inner sum is a signature-subgroup alternant
multiplied by the sign of \(s_i\). The identity works for any summand with
values in a commutative ring. `harrisEllipticWeylAlternants_diagonal` applies
the identity to functions of diagonal coordinates, using the pullback
action by inverse permutations. The factor \(s_i^{-1}=s_i\) puts the \(i\)th
entry in the negative position.

The decomposition is the finite Weyl group calculation behind the
stable-class character sum in the proof of Lemma 3.1 of Kottwitz,
[*On the \(\lambda\)-adic representations associated to some simple
Shimura varieties*](https://doi.org/10.1007/BF02100620), pp. 658–659.
