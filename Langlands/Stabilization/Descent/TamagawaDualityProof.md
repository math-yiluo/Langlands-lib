# Duality for the degree-one cokernel

`Langlands.Stabilization.Descent.tamagawaDuality` proves
`TamagawaDualityStatement` of the module `TamagawaDuality`, the step from adelic
classes to the cokernel of (2) in Mœglin–Waldspurger, *Stabilisation de
la formule des traces tordue*, vol. 2, VII.7.14, p. 911. The pairings of
Kottwitz–Shelstad, *Foundations of twisted endoscopy*, Lemma C.2.A,
p. 148, enter only as the hypotheses `a`, `b` of the statement; the proof
does not construct them.

## An abstract duality lemma

The private lemma `dual_kernel` works with commutative groups
\(A,B,X,Y\), homomorphisms \(f\colon A\to B\) and \(g\colon Y\to X\), an
isomorphism \(a\colon A\cong\operatorname{Hom}(X,\mathbb C^\times)\) and
an injective homomorphism \(b\colon B\to\operatorname{Hom}(Y,\mathbb
C^\times)\) with \(b(f(x))(y)=a(x)(g(y))\). It gives an isomorphism
\[
 e\colon \ker f\;\cong\;\operatorname{Hom}(X/\operatorname{im} g,\mathbb C^\times),
 \qquad e(x)([y])=a(x)(y).
\]

1. *Kernel criterion.* An element \(x\) lies in \(\ker f\) exactly when
   \(\operatorname{im} g\subseteq\ker a(x)\). If \(f(x)=1\), then
   \(a(x)(g(y))=b(1)(y)=1\). Conversely, if \(a(x)\) kills
   \(\operatorname{im} g\), then \(b(f(x))\) is trivial on every \(y\), so
   \(b(f(x))=b(1)\) and \(f(x)=1\) by injectivity of \(b\).
2. *The map.* For \(x\in\ker f\) the character \(a(x)\) descends to the
   quotient by `QuotientGroup.lift`; this is multiplicative in \(x\)
   because \(a\) is.
3. *Injectivity.* Two elements with the same descended character have
   the same values \(a(x)(y)\) on all representatives \(y\), hence equal
   images under \(a\), hence are equal.
4. *Surjectivity.* Given a character \(\chi\) of the quotient, surjectivity
   of \(a\) gives \(x\) with \(a(x)=\chi\circ\pi\), where \(\pi\) is the
   projection. This character kills \(\operatorname{im} g\), so \(x\in\ker
   f\) by the criterion, and \(x\) maps to \(\chi\).

The formula \(e(x)([y])=a(x)(y)\) holds by definition.

## The theorem

Let \(f\) be `(toTorus R).onH0`, the last map of the adelic sequence, and
\(g\) be `(dualRestriction R).onH0`, the map (2) on \(H^0\) of the
character complexes. The adjointness hypothesis of the statement is the
hypothesis of `dual_kernel` for these maps, which gives
\(j\colon\ker f\cong\operatorname{Hom}(X/\operatorname{im}g,\mathbb
C^\times)\) with \(X=\) `(coverCharacters R).H0`.

Under the vanishing and discreteness hypotheses, the third part of
`tamagawaTriangle` (the proof of `TamagawaTriangleStatement`) gives an
isomorphism from `R.DegreeOneCokernel` to \(\ker f\) sending the class
of \(x\) to `(toCover R).onH0 x`. The composite of the two isomorphisms
is the required one, and the two representative formulas give
\[
 e([x])([y]) = a\bigl((\text{toCover }R)(x)\bigr)(y).
\]

For the index, `R.d` is by definition the cardinality of
`R.DegreeOneCokernel`; the isomorphism identifies it with the
cardinality of the character group of \(X/\operatorname{im}g\). This
quotient is finite because \(X\) is finite by hypothesis, and \(\mathbb
C\) is algebraically closed, so it has enough roots of unity. Mathlib's
`CommGroup.card_monoidHom_of_hasEnoughRootsOfUnity` then equates the
cardinality of the character group with that of the quotient, which is
the index of \(\operatorname{im}g\).
