# Irreducibility of the Harris compact-finite vectors

`Langlands.Shimura.harrisUnitaryKFiniteIrreducibilityByProjection` proves
`Langlands.Shimura.HarrisUnitaryKFiniteIrreducibilityStatement`. It uses the actual norm-one
group and identifies its compact subgroup `harrisUnitaryCompact` with `harrisUnitaryK`.

For positive rank, let \(C=\overline W\) in the Hilbert space and let \(P\) be the orthogonal
projection onto \(C\). The compact group \(K\) preserves \(C\), so unitarity implies that \(P\)
commutes with \(K\) and sends compact-finite vectors to compact-finite vectors.
`harrisUnitary_isAdmissible` supplies admissibility, and
`mem_compactSubrepresentation_of_mem_closure` gives \(C\cap H_{K\text{-fin}}=W\).
In particular \(Pv\in W\) for each compact-finite \(v\).

For a real Lie model element \(X\), use \(c(t)=\exp(tX)\).
`isHarrisUnitaryTangent_exp` identifies this curve as a tangent curve in the statement.
In the exponential chart at the identity, the curve is given near zero by \(t\mapsto tX\).
Thus for a smooth vector \(v\), the derivative at zero of \(\pi(c(t))v\) is
\(D_X v\), the genuine orbit derivative `lieDerivative`.

If \(v,u\) are smooth and compact-finite, the hypothesis gives derivatives \(a,b\in W\)
at zero for the orbits of \(Pv,Pu\). Differentiate the constant inner products of the
orbit pairs \((v,Pu)\), \((Pv,u)\), and \((Pv,Pu)\). Orthogonal projection is self-adjoint
and fixes \(a,b\), so the three equations give

\[
\langle PD_Xv,u\rangle+\langle Pv,D_Xu\rangle=0.
\]

`dense_finiteSmoothVectors` gives density of the compact-finite smooth vectors in the
smooth vector topology defined by word derivatives. In that topology the empty word and
the word \([X]\) give continuous maps \(v\mapsto v\) and \(v\mapsto D_Xv\).
The identity extends by continuity in each argument to all smooth \(v,u\).

The translates \(\pi(c(t))v,\pi(c(t))u\) are smooth vectors. By the one-parameter
subgroup law, the identity at those translates says that
\(t\mapsto\langle P\pi(c(t))v,\pi(c(t))u\rangle\) has derivative zero.
This coefficient is constant. Smooth vectors are norm dense by `lieGroupSmoothDensity`,
so the coefficient identity holds for all Hilbert vectors. Unitarity gives
\(P\pi(c(t))=\pi(c(t))P\). The compact subgroup and these exponentials generate
the group by `harrisUnitaryGroup_eq_top_of_compact_exp`. Hence \(C\) is invariant,
and irreducibility forces the nonzero \(C\) to be the whole Hilbert space. The
compact-finite closure identity then gives the conclusion.

At rank zero the matrix group is trivial. The complex line spanned by any nonzero
vector in \(W\) is closed and invariant, so it is the entire Hilbert space.

## Mathematical source

This is the Harris norm-one case of the compact-finite irreducibility result in
A. W. Knapp, *Representation Theory of Semisimple Groups: An Overview Based on Examples*,
Princeton University Press, 1986. Theorem 8.1 supplies the classical admissibility
result (printed pp. 205–207, PDF pp. 219–221). Proposition 8.5 treats the smooth
compact-finite part (printed p. 208, PDF p. 222). Theorem 8.9 and Corollaries 8.10–8.11
give the closure and irreducibility results (printed p. 212, PDF p. 226).
The proof here obtains closure invariance by integrating the weak derivative
identity for the orthogonal projection. It uses smooth vectors through the
derivative-topology density theorem and applies the tangent hypothesis directly to
the projected vectors.

The retained source is `knapp-1986-representation-theory-semisimple-groups`, SHA-256
`a8ae5776789005035f477f7ea79ee4a268ad43b2d84a607d55b4bedf763dbe75`.
