# Finite adelic unitary conjugacy for rational Harris similitudes

Suppose \(a\) is an ambient rational conjugator, so the two underlying units
are \(g\) and \(a^{-1}ga\), and the Gram element \(m=a\sigma(a)\) commutes
with \(g\). If the two units are unitarily conjugate at every finite
completion of the totally real field \(E\), the theorem
`exists_finiteAdelicUnitaryConjugator` produces a unitary conjugator over
\(\mathbb A_{E,f}\otimes_E A\) in the division case.

At almost every \(v\), evaluate the cofinite Gram solution \(t\) in the
centralizer. Then \(t_v\sigma_v(t_v)=\sigma_v(t_v)t_v=m_v\), so \(t_v\)
is a unit and \(t_v^{-1}a_v\) is a unitary conjugator. The value of this
conjugator is \(\sigma_v(t_v)\sigma_v(a_v)^{-1}\), and its inverse is
\(a_v^{-1}t_v\). Both are evaluations of finite adelic tensors, so their
basis coordinates are integral at almost all places. At the remaining
places use the given local conjugators. `unitsOfCoordinates` assembles
the family into a finite adelic unit. Equality of the evaluations at
all places verifies its unitary norm and conjugation equations.
[Gram values in finite adelic coordinates](HarrisKottwitzFiniteGram.md)

The equivalence `finiteAdelicScalarEquiv` identifies the two finite adelic
tensor realizations over \(\mathbf Q\) and over \(E\). It preserves the
involutions and the diagonal units. The theorem
`isConj_finiteAdelic_of_stableReal_of_localUnitary` starts with rational
similitudes in the same stable real class. Conjugacy over \(\mathbf C\)
then supplies an ambient rational transporter with centralizing Gram element. The
assembled unitary conjugator transfers to the rational finite adelic
similitude group and proves ordinary conjugacy there.
