# A Cartan criterion for abelian subalgebras

`lieSubalgebraCentralizer` consists of the Lie algebra elements commuting
with a given Lie subalgebra. For an abelian subalgebra \(\mathfrak h\), choose
a Cartan subalgebra \(\mathfrak t\) of its centralizer. Since \(\mathfrak h\)
lies in the center of the centralizer, it lies in \(\mathfrak t\).
If \(Y\) normalizes \(\mathfrak t\) in the ambient Lie algebra, then for every
\(X\in\mathfrak h\), the bracket \([X,Y]\) lies in \(\mathfrak t\), so
\([X,[X,Y]]=0\). When this implies \([X,Y]=0\), \(Y\) belongs to the centralizer,
where self-normalization forces \(Y\in\mathfrak t\). Thus \(\mathfrak t\) is
a Cartan of the ambient Lie algebra. Equality of dimensions makes
\(\mathfrak h\) itself a Cartan when it has dimension equal to the Lie algebra rank.

An abelian subalgebra stable under the involution satisfies this criterion
for containment. Each \(X\) in it commutes with \(X^\dagger\).
When \([X,[X,Y]]=0\), involution stability of the centralizer of \(X\)
gives \([X^\dagger,[X,Y]]=0\). The trace adjoint identity then makes the
squared trace norm of \([X,Y]\) zero, forcing \([X,Y]=0\).
In particular, an abelian involution-stable subalgebra of rank dimension
is a Cartan. This criterion serves the Cartan structure in Wallach,
*Real Reductive Groups I* (1988), §2.3, pp. 56–57.
