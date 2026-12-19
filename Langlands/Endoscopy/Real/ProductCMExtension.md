# A Hecke character from the open subgroup cut out by the conjugation ratio

This module gives an extension criterion on the actual ideles of a CM field
$E$. It is designed for the two-element diagonal group of the orthogonal
plane in Arthur, *The Endoscopic Classification of Representations.
Orthogonal and Symplectic Groups*, §6.3, pp. 328–329
(`arthur-2013-endoscopic-classification`, SHA-256
`a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`).
The use of the open subgroup below is derived from the CM conjugation-ratio
calculation in `Langlands.Global.Arithmetic.CMHalfWeightFiniteControl` and
the extension argument in `Langlands.Topology.ComplexCharacterExtension`.

## Extension

Write $J_E$ for the ideles, $c$ for CM conjugation and $r(x)=x/c(x)$.
The subgroup `domain` is the inverse image under $r$ of the ideles with
integral unit coordinates at all finite places. It is open by continuity
of $r$. It contains all integral ideles. An infinity idele belongs to it,
as does any idele supported at a single finite place fixed by $c$. In the
latter case the valuations at the fixed place cancel, and at all other
places both coordinates are one. This is `finite_mem`.

Assume the order of the roots of unity in $E$ is two. Choose $b\in E^\times$
with $r(b)=-1$. Let $D$ be a continuous complex character on $J_E$ trivial
on the fixed ideles and taking value one at the principal idele of $b$.
Then `extend` gives a Hecke character $\chi$ whose pullback to `domain`
equals $D$. This agreement is `Agrees D χ`.

Indeed a principal idele in the subgroup has integral conjugation ratio.
`exists_torsion_of_integral_conjugationRatio` puts it in the torsion units,
so `ratio_sign` makes the ratio $1$ or $-1$. In the first case the
principal idele is fixed. In the second, dividing by the principal idele of
$b$ makes it fixed. Thus $D$ kills the kernel of the map from `domain` to
idele classes. That map is open because it restricts an open quotient map
to an open subgroup. The continuous character extension theorem along
open maps now applies without raising the prescribed character to a power.

## Properties of the extension

* `Agrees.infinity` and `Agrees.finite` give the full restrictions at
  infinity and at the finite places fixed by conjugation.
* If $D$ is trivial on the fixed ideles, `fixed` and `real` show that the
  pullback of $\chi$ kills them, including the ideles of the maximal real
  subfield. `conjugate` gives $\chi(c(x))=\chi(x)^{-1}$ on idele classes
  by applying this to the product of an idele with its conjugate.
* If $D$ kills the integral ideles with trivial infinity part, `unramified`
  gives unramifiedness at every finite place of $E$.
* If $D$ has absolute value one on the integral ideles, `unitary` gives
  unitarity on the full idele class group. Each class raised to the positive
  exponent `classExponent E` has an integral representative, so the same
  power of its absolute character value is one.

These statements concern a Hecke character on the quadratic field.
Determining the inducing data, the automorphic induction and its local
transfer to the standard coordinates requires further arguments.
