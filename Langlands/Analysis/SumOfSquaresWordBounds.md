# Bounds on words in skew-symmetric operators

Let \(X_i\) be a finite family of skew-symmetric operators preserving a common
linear subspace \(D\) of a complex Hilbert space. Assume that the commutators
\([X_i,X_j]\) lie in the complex span of the \(X_i\), and set
\(P=1-\sum_i X_i^2\). The definition `wordNorm` takes the supremum of the norms
\(\|X_{i_1}\cdots X_{i_m}x\|\) over words of length \(m\). The empty word acts as
the identity.

The proof of `wordNorm_le_norm_pow` bounds `wordNorm X m x` by a constant
times \(\|P^m x\|\). The commutator formula for words bounds \([P,X_w]x\) by
a constant times the maximal norm for length \(m+1\). For \(y=X_wx\), the
identity
\(\operatorname{Re}\langle Py,y\rangle=\|y\|^2+\sum_i\|X_i y\|^2\)
then bounds the squared maximal norm for length \(m+1\) by
\(d_m(x)(d_m(Px)+C_m d_{m+1}(x))\), where \(d_j\) is the maximal norm for
length \(j\). Completing the square gives an estimate linear in \(d_m(Px)\)
and \(d_m(x)\). The resolvent contraction gives \(\|x\|\leq\|Px\|\),
allowing induction on \(m\).
