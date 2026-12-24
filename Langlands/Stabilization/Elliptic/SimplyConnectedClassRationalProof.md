# Rational points of Galois-stable strongly regular classes over the algebraic closure: proof

This module proves `SimplyConnectedClassRationalStatement` (module `Langlands.Stabilization.Elliptic.SimplyConnectedClassRational`) as the theorem `simplyConnectedClassRational`. The statement is Steinberg, *Regular elements of semi-simple algebraic groups*, Publ. Math. IHÉS 25 (1965), Theorem 1.7, for strongly regular points over the algebraic closure $\bar F$ of a field $F$ of characteristic zero.

The proof does not repeat Steinberg's argument. It uses the Library's Steinberg class quotient, `Langlands.GroupScheme.quasiSplitSteinbergQuotient` (module `Langlands.GroupScheme.Rational.QuasiSplitSteinbergQuotient`). For a simply connected quasi-split group $D$ over a field it gives a scheme $V$ over $F$ and a morphism $\rho : D \to V$ with three properties:

1. $\rho$ is invariant under conjugation, on points over every test object;
2. two points of $D$ over a field with the same image under $\rho$, the second one strongly regular (its all-test centralizer lies in a closed torus), are conjugate over some field extension;
3. an $F$-point of $V$ that is the image under $\rho$ of a strongly regular point over some field is the image of an $F$-point of $D$.

The Library cites Steinberg (1965), 6.6, 6.10, 7.9, 9.4 and 9.19, and Borel–Springer, *Rationality properties of linear algebraic groups II* (1968), 8.2 and 8.6, for them. The proof applies them with the field $\bar F$ itself.

## Helper lemmas

The namespace `SimplyConnectedClassRationalProof` holds three lemmas.

- `exists_rationalPoint_of_fixed`: let $K/k$ be a Galois extension, possibly infinite, and $X$ a scheme over $k$. A $K$-point $z$ of $X$ over $k$ that is fixed by every $\sigma \in \operatorname{Aut}(K/k)$ (that is, $z \circ \operatorname{Spec}(\sigma) = z$) comes from a $k$-point of $X$. The proof is that of `TorusDensity.exists_rationalPoint_of_fixed` (module `Langlands.GroupScheme.Torus.RationalDensity`), which assumes $K/k$ finite. The point $z$ lands in an affine open $\operatorname{Spec} R$ of $X$, so it is a ring map $\psi : R \to K$. Every value of $\psi$ is fixed by the Galois group, hence lies in $k$ by `InfiniteGalois.mem_range_algebraMap_iff_fixed` (Mathlib's infinite Galois theory). So $\psi$ factors through $k$. The resulting $k$-point is a section of $X \to \operatorname{Spec} k$: its composite with $X \to \operatorname{Spec} k$ is an endomorphism of $\operatorname{Spec} k$ that becomes the identity after composing with $\operatorname{Spec} K \to \operatorname{Spec} k$, and $k \to K$ is injective.
- `exists_section_of_isAlgClosed`: a nonempty quasi-compact scheme $Y$, locally of finite type over an algebraically closed field $K$, has a $K$-point. A nonempty quasi-compact space has a closed point, and Mathlib's `pointOfClosedPoint` turns a closed point of a scheme locally of finite type over an algebraically closed field into a section.
- `exists_conj_of_extension`: let $D$ be affine and locally of finite type over $F$, $K$ an algebraically closed extension of $F$, $x$ an $F$-point and $w$ a $K$-point of $D$. If, for some field $E$ over $F$ and a morphism $q : \operatorname{Spec} E \to \operatorname{Spec} K$ over $F$, the restrictions of $x$ and $w$ to $E$ are conjugate by a point of $D$ over $E$, then $x$ and $w$ are conjugate by a point of $D$ over $K$. The transporter, the fibre product of $w$ with the conjugation-orbit map `D.conjugationOrbitMap x` (module `Langlands.GroupScheme.ConjugacyTransporter`), is a scheme over $K$. It is nonempty, because the conjugator over $E$ gives a point of it. It is locally of finite type and quasi-compact over $K$, as base changes of the orbit map, which is a morphism between schemes locally of finite type and affine over $F$. By the previous lemma it has a $K$-point, and the second projection of that point is the conjugator over $K$.

## The main theorem

Let $D$, $c : C \to D$ and $y \in D(\bar F)$ be as in the statement. The extension $\bar F/F$ is Galois, because $F$ has characteristic zero. $D$ is affine and smooth over $F$, since it is connected reductive (`IsQuasiSplit.isConnectedReductive`). Let $w$ be the point of $D$ with values in $\bar F$ corresponding to $y$ (`baseChangeBasePointsEquiv`). The base change $C_{\bar F}$ is a torus (`IsTorus.baseChange`, module `Langlands.GroupScheme.Torus.BaseChange`), and $c_{\bar F}$ is a closed subgroup (`IsClosedSubgroup.baseChange`, module `Langlands.GroupScheme.SubgroupBaseChange`). So $w$ is strongly regular in the sense of properties 2 and 3, with torus $C_{\bar F}$.

1. **The class of $w$ in $V$ is rational.** Let $\sigma \in \operatorname{Aut}(\bar F/F)$. By Galois stability, $\sigma(w)$ is conjugate to $w$ by a point of $D$ over $\bar F$, and property 1 gives $\rho(\sigma(w)) = \rho(w)$. As $\rho$ is defined over $F$, the point $\rho(w)$ of $V$ is fixed by $\sigma$. By `exists_rationalPoint_of_fixed` it is the base change of an $F$-point $v$ of $V$.
2. **A rational point in the fibre.** Property 3, applied to $v$ and the strongly regular point $w$ over $\bar F$, gives $x \in D(F)$ with $\rho(x) = v$.
3. **Conjugacy over $\bar F$.** The restriction of $x$ to $\bar F$ and $w$ have the same image $v$ under $\rho$. By property 2 they are conjugate over some field extension $E$ of $\bar F$. By `exists_conj_of_extension` they are conjugate over $\bar F$: $g' x g'^{-1} = w$ for some point $g'$ of $D$ over $\bar F$.
4. **Conclusion.** Take $\gamma_0 = x$ and $g$ the point of $D_{\bar F}$ corresponding to $g'^{-1}$. Then $g y g^{-1}$ is the base change of $\gamma_0$, which is checked after applying the bijection `baseChangeBasePointsEquiv`.

The proof uses only the standard axioms.

## Relation to the sources

The deep input, Steinberg's class map with its fibres and its rational points, is the Library theorem `quasiSplitSteinbergQuotient`. The steps above deduce the theorem from it: a Galois-stable class has a Galois-fixed, hence rational, image in the quotient; the fibre over that rational point contains a rational point; and conjugacy over an extension of $\bar F$ descends to $\bar F$.
