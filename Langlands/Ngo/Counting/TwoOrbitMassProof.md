# Two classes in the twisted quotient

`Langlands.Ngo.Counting.twoOrbitMass` proves
[`TwoOrbitMassStatement`](TwoOrbitMass.md), the group action calculation
in Ngô’s Example 8.1.15. Write \(A=\ker c\) and
\(A^\sigma=\{a\in A\mid \sigma(a)=a\}\). The two classes have
representatives and automorphism orders as follows, for any lift \(q\)
of \(d^{-1}\) along \(c\).

| Representative | Point | Twist | Automorphism order |
| --- | --- | --- | --- |
| \(x\) | \(r(1)\) | \(s^{-1}\) | \(1\) |
| \(y\) | \(z(1)\) | \(q\) | \(\lvert A^\sigma\rvert\) |

## Reducing to the two origins

The bijection \(P\sqcup B\to M\) makes \(r\) and \(z\) injective with
disjoint images. An object \((m,p)\) satisfies \(p\cdot\tau(m)=m\),
so the equations \(\tau(r(1))=r(s)\) and \(\tau(z(1))=z(d)\) give
the two objects in the table. An arrow labelled \(g\) out of \(x\)
lands over \(r(g)\), ruling out an arrow to \(y\).

For any object \(w\) over \(r(g)\), translate by \(g^{-1}\) using the
[twisted action](TwistedPoint.md). The resulting object lies over
\(r(1)\), and its twist \(p\) satisfies \(r(ps)=r(1)\). Hence
\(p=s^{-1}\) and the label \(g\) gives an isomorphism from \(x\) to \(w\).

For \(w\) over \(z(i)\), choose \(g\) with \(c(g)=i\). Now
\(g^{-1}\cdot w\) lies over \(z(1)\), and its twist \(p\) satisfies
\(z(c(p)d)=z(1)\). Thus \(c(p)=d^{-1}=c(q)\). Apply Lang
surjectivity to \(pq^{-1}\in A\) to find \(a\in A\) with
\(a\sigma(a)^{-1}=pq^{-1}\). This label fixes the point \(z(1)\)
and changes the twist of \(y\) to
\[
  aq\sigma(a)^{-1}=a\sigma(a)^{-1}q=p.
\]
Consequently \(ga\) gives an isomorphism from \(y\) to \(w\).

## Stabilizers and mass

An endomorphism of \(x\) must have label \(1\) by injectivity of \(r\),
so it is the identity. At \(y\) a label \(a\) fixes the point exactly
when \(c(a)=1\). It fixes the twist exactly when
\(aq\sigma(a)^{-1}=q\), equivalently \(\sigma(a)=a\) by commutativity.
The proof uses `ActionCategory.stabilizerIsoEnd` to obtain a bijection
between endomorphisms of \(y\) and `FixedKernel c σ`. This gives both
finiteness and the indicated order.

The helper `massOfTwoClasses` sends `true` to the class of \(x\) and
`false` to that of \(y\). Separation and the two reductions above make
this a bijection onto the skeleton. Conjugation by an isomorphism
transports finiteness of endomorphisms to every object. This proves
`IsFinite` even when the set of objects is infinite. Applying
`Langlands.GroupoidCardinality.weightedCard_eq_sum` to the bijection and
evaluating the sum over `Bool` gives, for each invariant weight \(f\)
with values in a characteristic zero field,
\[
  \operatorname{weightedCard}(f)=f(x)+\frac{f(y)}{|A^\sigma|}.
\]
