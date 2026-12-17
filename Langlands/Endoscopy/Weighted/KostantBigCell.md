# Normalized transport to a Kostant value

Fix a split pinning $p$ over a field $k$. A `RegularCartan p` consists of
a torus tangent and its character coordinates in the sense of
`Ngo.IsToralTangent`, with all the root differentials nonzero.
`RegularCartan.vector` is its image $H$ in the ambient Lie algebra.
`RegularCartan.value` gives $\alpha(H)$ as a unit of $k$. This regularity
condition is equivalent to invertibility of the root discriminant, which
is the product of the root forms.

Write $f$ for `Ngo.principalMinus p`. `IsKostantValue p H Y` requires
$Y$ to lie in $f+\mathfrak z(\operatorname{principalPlus}(p))$ and to
have the same image as $H$ under a map satisfying `Ngo.IsCharacteristicMap`.
By `Ngo.IsKostantSection` these are exactly the conditions for $Y$ to
be the section value at the characteristic of $H$ when such a section
for the given map is fixed.

`kostantUPlus` and `kostantUMinus` are the groups $U^+(k),U^-(k)$
contracted by the positive cocharacter of the pinning and its opposite.
`IsNormalizedKostantLift p H Y g` means
$$
  \operatorname{Ad}(g)H=Y,\qquad g\in U^+(k)U^-(k).
$$
The order corresponds to the slice translated by the **lowering** vector.

`KostantBigCellStatement` assumes `Ngo.GoodCharacteristic`, allowing
characteristic zero and characteristic greater than twice the Coxeter
bound of the base. It asserts that for every regular $H$ as above
there exists $v\in U^-(k)$ carrying $H$ to $H+f$. For every Kostant
value $Y$ as above it asserts that some $u\in U^+(k)$ carries $H+f$
to $Y$, and that there is exactly one normalized lift $g$. The product
$uv$ gives such a lift. Uniqueness is among all normalized lifts, with
no intermediate-value condition on their factorizations.

The two steps come from the regular toral orbit calculation in Kottwitz
§4.2 and the unipotent description of the slice in §2.4, with the choice
of signs in §4.3. Over a split field one can seek the first step by
successively solving in negative root spaces using the units
$\alpha(H)$. For the second, the principal grading provides the
splitting by the image of $\operatorname{ad}(f)$ from the next degree
and the centralizer of the raising vector. Uniqueness of the normalized
lift reflects the toral stabilizer of $H$ and uniqueness of big cell
coordinates. The assertion over fields of positive characteristic is
a derived extension of this construction. Kottwitz works in characteristic
zero. This statement gives no formula for a Weyl or Galois transition.

## Sources

* Kottwitz, `kottwitz-transfer-lie-1999-pdf`, §2.4 p. 129 and §§4.2–4.3 pp. 133–135, SHA-256 `061b0afa0463613f86b5320cf657f635c466126df2c2d88daa15408f16f862f7`.
* Ngô, `ngo-2010-fundamental-lemma-published`, §§1.1–1.2 pp. 8–9, SHA-256 `63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.
