# Linear algebra for the split rank bound

`RealReductiveGroup.commute_of_mem_cartan_of_mem_pSpace` shows that an
element of \(\mathfrak h\cap\mathfrak p\) commutes with every element of
the Cartan subalgebra \(\mathfrak h\). This is a linear algebra
consequence of the positive involution in Wallach, *Real Reductive
Groups I* (1988), §2.1.1, and the nilpotence of a Cartan subalgebra.

For \(X^\dagger=X\), cyclicity of the regular trace makes
\([X,-]\) self-adjoint for the pairing
\(\operatorname{Tr}(L_{Z^\dagger W})\). Positivity then gives
\([X,[X,Z]]=0\Rightarrow[X,Z]=0\). Nilpotence on the Cartan subalgebra
kills an iterate of \([X,-]\) on each Cartan element, and induction
reduces that iterate to the first commutator.

The signature matrix \(J\) is diagonal with entries \(1\) and \(-1\).
In \(A+JAJ=0\) each entry linking two indices of the same sign vanishes.
This yields `matrix_eq_zero_of_definite_signature` for a definite form.
For a mixed signature with one sign appearing only at the index \(s\),
only the \(s\)-row and \(s\)-column can have nonzero entries. If \(A\)
is a nonzero Hermitian matrix of this form, choose \(j\) with
\(A_{js}\ne0\). For any commuting Hermitian matrix \(B\) of the same
form, the \((i,j)\) entry of \(AB=BA\), for \(i\ne s\), gives
\(A_{is}\overline{B_{js}}=B_{is}\overline{A_{js}}\).
The case \(i=j\) forces the proportionality factor to be real, and
Hermitian symmetry gives the same factor on the \(s\)-row.
Consequently `finrank_le_one_of_commuting_signature` bounds a
commuting real subspace by the line spanned by any nonzero member.
