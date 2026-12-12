# Arithmetic Frobenius in the unramified completion of a number field

`UnramifiedCompletionFrobeniusEmbeddingStatement` concerns a finite Galois
extension of number fields \(L/K\), a finite place \(p\) of \(K\), and a place
\(q\) of \(L\) above \(p\) that is unramified over \(K\). Put \(F=K_p\),
\(B=L_q\), and \(d=[B:F]\). The statement gives an \(F\)-automorphism \(c\)
of \(B\) of order \(d\) and a `FrobeniusFieldEmbedding` of \(B\) into the
fraction field of the completed maximal unramified integers over \(F\).
The image is the fixed field of the \(d\)-th power of arithmetic Frobenius,
and the embedding intertwines \(c\) with arithmetic Frobenius. Its
restriction to \(F\) is `completedBaseFieldMap`. On elements of \(L\)
inside \(B\), the automorphism \(c\) acts by the ideal-theoretic arithmetic
Frobenius `arithFrobAt` at \(q\).

The formulation combines the arithmetic Frobenius of an unramified prime
with the unramified completion coordinates given by
`exists_linearFrobeniusFieldEmbedding`. The comparison uses the residue
field identification between the prime quotient of \(\mathcal O_L\) and
the residue field of \(L_q\). The arithmetic normalization takes the
\(\#\kappa(p)\)-power map on residue elements, as in Artin and Tate,
*Class Field Theory* (2009), Chapter X, §2, printed p. 76.
