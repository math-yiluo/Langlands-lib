# Lifting restricted intertwiners through a separating family of self-twists

Let \(N\) be a normal subgroup of finite index of a group \(G\) containing every commutator, and
\(Z\) a subgroup with \(ZN\) (written `Z ⊔ N`) normal of finite index. Let
\(\psi\colon Y\to\mathrm{Hom}(G,\mathbb C^\times)\) be a homomorphism from a group \(Y\) such that
every \(\psi(y)\) is trivial on \(ZN\) and an element of \(G\) on which every \(\psi(y)\) is trivial
lies in \(ZN\). Let \(\rho\), \(\sigma\) be complex representations of \(G\) on which \(Z\) acts by the
same character \(\omega\), and suppose \(\rho\cong\rho\otimes\psi(y)\) for every \(y\). Then a nonzero
intertwiner between the restrictions of \(\rho\) and \(\sigma\) to \(N\), in either direction, gives a
nonzero intertwiner of representations of \(G\) in the same direction. Neither representation is
assumed irreducible. The twist \(\sigma\otimes\chi\) is `Langlands.twist χ σ`.

This is a Clifford-theoretic argument: a nonzero intertwiner of the restrictions to \(N\) produces
a nonzero intertwiner into a twist by a character of \(G/N\), and the hypotheses force that
character into the family of self-twists of \(\rho\).

- `twist_eq_one_of_intertwining Z ρ σ ω hω hω' χ t ht`: if \(t\colon\rho\to\sigma\otimes\chi\) is a
  nonzero intertwiner and \(Z\) acts on \(\rho\) and \(\sigma\) by \(\omega\), then \(\chi\) is trivial on
  \(Z\). For \(v\) with \(t(v)\neq0\) and \(z\in Z\), intertwining gives
  \(\omega(z)t(v)=\chi(z)\omega(z)t(v)\).
- `exists_eq_of_twist_intertwining`: a character \(\chi\) trivial on \(N\) admitting such a nonzero
  intertwiner is trivial on \(ZN\), hence equals some \(\psi(y)\)
  (`CharacterSeparation.exists_eq_of_separating`, which uses that \(G/ZN\) is abelian).
- `exists_intertwining_of_restriction`: from a nonzero \(N\)-intertwiner
  \(\rho|_N\to\sigma|_N\), `exists_twist_intertwining_of_finiteIndex` (module
  `Langlands.Representation.Clifford.FiniteIndexTwist`) gives a character \(\chi\) trivial on \(N\)
  and a nonzero \(G\)-intertwiner \(t\colon\rho\to\sigma\otimes\chi\). Then \(\chi=\psi(y)\) for some
  \(y\), so \(t\) is also a \(G\)-intertwiner \(\rho\otimes\psi(y^{-1})\to\sigma\), and composing with an
  isomorphism \(\rho\cong\rho\otimes\psi(y^{-1})\) gives a nonzero intertwiner \(\rho\to\sigma\).
- `exists_intertwining_of_restriction_symm`: the same for a nonzero \(N\)-intertwiner
  \(\sigma|_N\to\rho|_N\). Here `exists_twist_intertwining_of_finiteIndex` gives a nonzero
  \(t\colon\sigma\to\rho\otimes\psi(y)\), and composing with the inverse of an isomorphism
  \(\rho\cong\rho\otimes\psi(y)\) gives a nonzero intertwiner \(\sigma\to\rho\).
