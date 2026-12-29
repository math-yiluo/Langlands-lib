# Removing the auxiliary character on a unit row

`AuxiliaryReductionStatement` isolates the scalar cancellation in
Waldspurger, *L’endoscopie tordue n’est pas si tordue*, manuscript of
15 May 2006, §5.1 (1)–(3), pp. 54–55. It uses the raw orbital integrals
and `rawFactor` of `Transfer.Matching`.

Write \(\pi:J\to H\) for the auxiliary extension, \(L\) for the
upstairs level, and \(K\) for the integral points of the endoscopic
model. Besides `TargetHyperspecial` the hypotheses require
\(\pi(L)=K\). Take a homomorphism \(c:J\to T\) to an affine commutative
group scheme and a character on \(T(F)\). The composite \(\Lambda\) on
\(J(F)\) must restrict to `S.χ` on the central kernel and be trivial
on \(L\). This includes the case of the abelian quotient used to
evaluate the character in §5.1. The hypotheses do not construct the
character from a dual cocycle or prove surjectivity on integral points.

The character is constant on rational points in each geometric
twisted conjugacy class. The auxiliary unit has the pointwise formula

\[
 f_1(x)=\Lambda(x)^{-1}1_K(\pi(x)).
\]

`projectedUnit S K r` integrates \(1_K\) along the twisted orbit of
\(\pi(r)\) in \(H(F)\), with trivial character. It uses the neutral
centralizer, Haar measure and quotient measure of `S` at \(r\).
The auxiliary orbital integral already uses this quotient. Hence for
every finite transversal \(R\) at a regular point \(q\),

\[
 SO_q(f_1)=\Lambda(q)^{-1}
     \sum_{r\in R}\operatorname{projectedUnit}(S,K,r).
\]

On an ambient-regular row `AuxiliaryClassesStatement` identifies the
projected representatives with a transversal downstairs. Keeping the
indices upstairs in the sum retains the given measures.

There is a unique coefficient \(\Delta_0(b,p)\) for every strong
projected point \(b\) and regular source point \(p\) such that

\[
  \operatorname{rawFactor}(B,q,p)=\Lambda(q)^{-1}\Delta_0(\pi(q),p)
\]

for all rows \(q\), with the corresponding equivalence of matching
conditions. In fact all lifts of a strong point are regular, and the
central transformation law of `Factors` makes the product of
\(\Lambda(q)\) with the raw factor independent of the lift. This gives
the coefficient with the discriminant ratio and twist scalar already
included. Cancelling the common scalar in `UnitMatches` leaves the
compatible measures, existence of source representatives and equality of
the projected sum with the source sum using \(\Delta_0\) on every row,
including the empty correspondence. Comparing this descended coefficient
with a separately normalized geometric factor downstairs is a distinct
question.
