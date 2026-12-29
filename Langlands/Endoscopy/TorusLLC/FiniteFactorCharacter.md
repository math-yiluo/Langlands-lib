# The section formula for rational torus characters

Let $K/F$ be finite Galois with group $G$, and $T$ an affine commutative
group scheme over $F$ split as a torus by $K$. Write $D=X_*(T_K)$.
`unitPoint` evaluates $\nu\in D$ at a unit $a\in K^\times$ in the
coefficient point group $T(K)$. By [tensor evaluation](FiniteTensorPoints.md),
`pointForm` pulls a complex character of $T(K)$ back to a linear form on
$K^\times\otimes D$ with values in the additive copy of $\mathbb C^\times$.
`baseCharacter` takes a linear form on the invariant tensors to a character
of $T(F)$. The identity `extend_fixedPoint` gives `baseCharacter_eq_iff`,
which equates extension of characters with restriction of forms.

Let $q:W\to G$ have a normalized section $s$, with an equivariant
homomorphism $r:\ker q\to K^\times$ for conjugation by $W$.
For a character $\varphi$ of $T(K)$, `factorProduct` is
$$
 Z_\varphi(w,\nu)=\prod_{g\in G}\varphi\big((g\nu)(r(s(g)w s(gq(w))^{-1}))\big).
$$
`factorSum_toMul` identifies it with the multiplicative version of the
[section sum](../../GroupTheory/SectionCocycleForms.md) for `pointForm`.
Thus it obeys the dual cocycle identity `factorProduct_mul`. On $n\in\ker q$,
`factorProduct_kernel` gives $\varphi$ on the extension of the rational
norm of $\nu(r(n))$, by the comparison of tensor and point norms.

Assume $r$ surjective and the pushed-out section cocycle class a Tate class.
Given a dual cocycle $z$ on $W$ in linear coordinates on $D$, trivial on
$\ker r$, `existsUnique_character` gives a unique character $\chi$ of
$T(F)$ characterized for all $\varphi$ by
$$
 \varphi|_{T(F)}=\chi\quad\Longleftrightarrow\quad
 \exists b:D\to\mathbb C^\times,\quad
 \frac{z(w)(\nu)}{Z_\varphi(w,\nu)}=\frac{b(q(w)^{-1}\nu)}{b(\nu)}
 \quad\text{for all }w,\nu.
$$
Here $b$ is a homomorphism and the values are written multiplicatively.
The proof uses `existsUnique_factorSum_character`, freeness of the split
cocharacter lattice and divisibility of the complex units. The equivalence
transports by `baseCharacter_eq_iff`. Uniqueness follows by extending a
second character along the injective point map to $T(K)$ and testing the
equivalence there. These characters are homomorphisms of abstract groups.
There is no continuity assumption.
