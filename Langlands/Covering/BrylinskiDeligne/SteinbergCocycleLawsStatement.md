# Algebraic identities for Steinberg cocycles

`Langlands.Covering.BrylinskiDeligne.SteinbergCocycleLawsStatement` formulates
Matsumoto's Proposition 5.7 for any field \(F\), any commutative coefficient
group \(A\), and any `SteinbergCocycle F A` satisfying (S1)–(S3) on \(F^\times\).
The field and the coefficient group have independent universe parameters.

- Part (a) gives \(c(a,b)=c(a,-ab)=c(-ab,b)=c(b^{-1},a)\) and
  \(c(a^2,b)=c(a,b^2)\) for all units \(a,b\).
- Part (b) gives a `SteinbergSymbol F A` with \(s(a,b)=c(a,b^2)\) and
  \(s(a,-1)=1\). Its two multiplicativity laws and its value \(1\) on unit
  pairs with field values summing to \(1\) are the bilinear Steinberg
  conditions of Lemma 5.6.
- Part (c) gives a `SteinbergCocycle F A` with \(d(a,b)=c(b,a)^{-1}\) and
  \(d(a,b^2)=s(a,b)=c(a,b)d(a,b)\). If \(c\) agrees pointwise with a
  `SteinbergSymbol F A`, then \(d(a,b)=c(a,b)\) and \(s(a,b)=c(a,b)^2\).
- Part (d) says that the central extension of the unit group defined by \(c\)
  is abelian exactly when \(s(a,b)=1\) for all units \(a,b\).

`SteinbergCocycle.toCentralTwoCocycle` uses the same values as \(c\) in the
normalized two-cocycle for the trivial coefficient action. It reorders
the factors in (S1) and uses \(c(1,1)=1\) from (S2) for normalization.
Part (d) tests commutativity of the group `c.toCentralTwoCocycle.Extension`
with its cocycle multiplication.

The source is H. Matsumoto, *Sur les sous-groupes arithmétiques des groupes
semi-simples déployés* (1969), Lemma 5.6 and Proposition 5.7(a)–(d), printed
pp. 28–29 (PDF pp. 29–30). The source ID is
`matsumoto-1969-sous-groupes-arithmetiques`, SHA-256
`4ac51e1290e2ab3c633d5a55378eb078f88d824bb3d28aac3585fce0595db5ca`.
