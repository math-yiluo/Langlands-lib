# Rational points of Galois-stable strongly regular classes over the algebraic closure

This module states one proposition and proves nothing: `SimplyConnectedClassRationalStatement`, Steinberg's theorem on rational points of Galois-stable conjugacy classes, for simply connected quasi-split groups and strongly regular points over the algebraic closure.

The module imports `Langlands.Stabilization.Elliptic.RationalTransferSteps`, for `IsGaloisStableClass`.

The notation is that of `Langlands.Stabilization.Elliptic.RationalTransferSteps`. $\bar F$ is `AlgebraicClosure F`, and a subscript $\bar F$ denotes base change along `algebraBaseMap F (AlgebraicClosure F)`. For a group scheme $H$ over $\bar F$, `rationalPoints H` is the group of points of $H$ over $\bar F$. `SectionPoints F D` is the group of rational points of $D$ over $F$, and `baseChangeSectionHom` extends a rational point of $D$ to a point of $D_{\bar F}$.

## Steinberg's theorem over the algebraic closure

`SimplyConnectedClassRationalStatement` has these hypotheses:

- $F$ is a field of characteristic zero (`[CharZero F]`);
- $D$ is a group scheme over $F$ that is simply connected (`IsSimplyConnected D`) and quasi-split (`IsQuasiSplit D`);
- $c : C \to D$ is a closed subgroup (`IsClosedSubgroup c`), and $C$ is a torus over $F$ (`IsTorus C`);
- $y$ is a point of $D_{\bar F}$ over $\bar F$ whose all-test centralizer lies in $C_{\bar F}$: for every scheme $Z$ over $\bar F$, every point $x$ of $D_{\bar F}$ over $Z$ that commutes with the restriction `toUnit Z ≫ y` of $y$ factors through $c_{\bar F}$;
- the geometric conjugacy class of $y$ is Galois-stable (`IsGaloisStableClass`, applied to the point `baseChangeBasePointsEquiv _ D y` of $D$ with values in $\bar F$): for every $\sigma \in \operatorname{Aut}(\bar F/F)$, $\sigma(y)$ is conjugate to $y$ by a point of $D$ over $\bar F$.

The conclusion: there are $\gamma_0 \in D(F)$ and $g \in D(\bar F)$ with $g y g^{-1} = \gamma_0$, the right side being the base change of $\gamma_0$.

**Relation to the sources.** Steinberg, *Regular elements of semi-simple algebraic groups*, Publ. Math. IHÉS 25 (1965), Theorem 1.7 (printed p. 51, PDF p. 4), says: let $G$ be simply connected over a perfect field $k$ and contain a Borel subgroup over $k$; then each semisimple conjugacy class over $k$ contains an element over $k$. A field of characteristic zero is perfect. Steinberg restates Theorem 1.7 as Theorem 9.8 (printed p. 73). In the proof of his Lemma 2.1 (printed p. 787), Kottwitz (1982) applies it to a regular element of a twisted maximal torus, which is semisimple because it lies in a torus. The statement here is the case of a strongly regular point, whose centralizer is the torus $C_{\bar F}$; such a point is semisimple, since it commutes with itself and so lies in $C_{\bar F}$. Over a perfect field, the class of such a point is defined over the field exactly when it is Galois-stable.

The Library holds the same theorem for points over a finite Galois extension $L$ of the base field, as `Langlands.GroupScheme.quasiSplitRegularClassRational` (module `Langlands.GroupScheme.Rational.QuasiSplitRegularClassRational`). There the centralizer lies in a closed torus over $L$, Galois stability is conjugacy over some field extension, and the conclusion is conjugacy over some field extension. The statement here differs from it as follows.

- The point $y$ is defined over $\bar F$. Every point of $D$ over $\bar F$ is defined over a finite Galois extension of $F$ inside $\bar F$, because $D$ is of finite type and $F$ has characteristic zero.
- The torus $C$ containing the centralizer is defined over $F$.
- The conjugating element $g$ is a point over $\bar F$.

## Use

Kottwitz, *Rational conjugacy classes in reductive groups*, Duke Math. J. 49 (1982), proves his Lemma 2.1 (printed p. 787, PDF p. 3) by applying Steinberg's theorem to a regular rational point of a twisted maximal torus of a simply connected quasi-split group. `TwistedTorusTransferStatement` (module `Langlands.Stabilization.Elliptic.TwistedTorusTransfer`) is his Corollary 2.2, read on rational points; this theorem, applied to the derived group, is the input from Steinberg in its proof.
