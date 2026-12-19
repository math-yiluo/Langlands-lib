# Comparison for represented finite type lattice quotients

`Langlands.Ngo.Counting.finiteQuotientComparison` proves
[`FiniteQuotientComparisonStatement`](FiniteQuotientComparison.md). This
is Ngô, *Le lemme fondamental pour les algèbres de Lie*, Corollary 8.1.14,
pp. 140–141, for scheme actions with represented finite type quotients by
a discrete torsion-free lattice as in Hypothesis 8.1.9, p. 138. The
coefficients lie in any field \(K\) of characteristic zero, and the
conclusion holds in every positive degree.

## The proof

The theorem introduces the finite field \(k\), the two actions and their
four hypotheses. It then applies `degreeMassComparison` from
[`LatticeComparisonProof`](LatticeComparisonProof.md). That theorem takes
exactly these data and hypotheses. Its conclusion is the remainder of the
statement, with the two `let`-bound Frobenius automorphisms \(\sigma\),
\(\sigma'\) written out as `geometricFrobeniusOnPoints`. The two forms
agree definitionally, so `exact` closes the goal.

## The argument of `degreeMassComparison`

[`LatticeComparisonProof`](LatticeComparisonProof.md) describes the
argument in detail. For each action, write \(A_n\) for `degreeMass` in
degree \(n\).

- *Finiteness.* The given lattice quotients \(G\to Q\), \(X\to Y\)
  transport the twist groupoids in each positive degree to those of the
  descended \(Q\)-action on \(Y\). These are finite by the component
  average formula, since the neutral kernel of \(Q(\bar k)\) has finitely
  many points fixed by each positive Frobenius power and so has
  \(Y(\bar k)\).
- *Refinement.* For a Frobenius-invariant character \(\chi\) of finite
  order, `latticeChoice` intersects the lattice with the kernel of
  \(\chi\). The new quotients are again of finite type, and \(\chi\)
  descends to a character \(\xi\) of \(Q(\bar k)\). The argument never
  uses separatedness of the space quotient, which is why
  `HasFiniteTypeLatticeQuotients` suffices.
- *Congruences.* Let \(B\) be the finite component group of \(Q\), and
  \(\tau\) geometric Frobenius on \(Y(\bar k)\). With fixed lifts
  \(s_i\in Q(\bar k)\) of the elements \(i\in B\), one has
  \(A_n=\sum_i \frac{\xi(s_i)}{|B|}C_i(n)\), where \(C_i(n)\) counts the
  points \(y\) with \(s_i\cdot\tau^n(y)=y\). For each \(i\) there is
  \(m>0\) with \(C_i(np)\equiv C_i(n)\pmod p\) for every prime
  \(p\equiv 1\pmod m\).
- *Separation.* Since \(K\) has characteristic zero, it is a rational
  vector space. If \(A_n\ne A'_n\), a rational linear functional
  \(\varphi\) satisfies \(\varphi(A_n-A'_n)=1\). Clearing the denominators
  of the weights \(\varphi(\xi(s_i)/|B|)\) gives \(d,e>0\) and
  \(M,M'>0\). Then \(d(\varphi(A_{np})-\varphi(A_n))\) and
  \(e(\varphi(A'_{np})-\varphi(A'_n))\) lie in \(p\mathbf Z\) for every
  prime \(p\equiv1\pmod{MM'}\). Mathlib's
  `Nat.exists_prime_gt_modEq_one` provides such a prime \(p\) above both
  the threshold \(N\) and \(de\). Equality at \(np\ge N\) then forces
  \(p\mid de\), a contradiction.

The same theorem also yields `latticeComparison`: separatedness is
dropped by `HasFiniteLatticeQuotients.finiteType`, and the coefficient
isomorphism with \(\overline{\mathbf Q}_\ell\) supplies characteristic
zero.
