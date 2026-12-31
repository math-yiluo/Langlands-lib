# Testing a Whittaker normalization by one coefficient

Let \(\rho\) be a complex representation of \(G\), let \(N\) be a subgroup
with character \(\chi\), and let \(S\) be a linear endomorphism.
`Langlands.Whittaker.HasWhittakerTest` asks for a linear functional \(f\)
and a vector \(v\) such that
\[
  \operatorname{Re} f(v)>0,\qquad
  \operatorname{Re}(\chi(n)^{-1}f(\rho(n)v))\ge 0,\qquad
  f(\rho(n)Sv)=f(\rho(n)v)
\]
for all \(n\in N\). The functional \(f\) need not be a Whittaker functional.
This is a criterion derived from compact character averaging in
`Langlands.Representation.Jacquet.CharacterAveraging`. It is designed to
test the scalar in Whittaker normalization, for example on a parabolically
induced representation using evaluation followed by a functional on
the inducing space.

`HasWhittakerTest.of_invariant` constructs such a test from an involution
\(\theta\) of the set \(N\) fixing the identity and preserving \(\chi\).
Suppose \(f(\rho(n)Sx)=f(\rho(\theta n)x)\) for all \(n,x\). Choose \(y\)
with \(f(y)=1\) such that \(f(\rho(n)y)\) is either zero or \(\chi(n)\).
Take \(v=y+Sy\). The two terms give nonnegative real parts after division
by \(\chi\), and they sum to two at the identity. Applying \(S\) to \(v\)
exchanges the two terms of the coefficient by involutivity of \(\theta\).

`HasWhittakerTest.fixes` assumes that \(\rho\) is smooth, \(\chi\) has
open kernel, and \(N\) has an increasing exhaustion by compact open
subgroups. Assume also that the Whittaker functionals form a complex
line and that precomposition by \(S\) preserves this space. The theorem
concludes that every such functional is fixed.

Indeed, write \(L\circ S=cL\) for a generator \(L\) of the line.
Every Whittaker functional vanishes on \(Sv-cv\), so this vector belongs
to the space of character relations by linear separation.
`eventually_characterAverage_eq_zero` gives a compact character average
\(P\) with \(P(Sv)=cP(v)\). The sum of \(f\) on the finite orbit of \(v\)
under the character-twisted action has positive real part, since it
includes \(v\). Hence \(f(Pv)\ne 0\). The coefficient equality on \(N\)
gives \(f(P(Sv-v))=0\) by `apply_characterAverage`. It follows that
\(c f(Pv)=f(Pv)\), so \(c=1\).
