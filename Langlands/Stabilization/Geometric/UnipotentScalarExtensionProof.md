# Proof of the scalar extension criterion

The proof of `unipotentScalarExtension` uses the closed embedding argument
of `Langlands.TraceFormula.GeometricKernel.PointJordan` over a field in
an arbitrary universe. It then compares the embedding with its scalar
extension under the specified identification of components.

For a matrix $M$ suppose that $P(k)=M^k$ for all natural numbers $k$,
where $P$ is a polynomial matrix. The $d$th forward difference of each
entry at $k$ is the corresponding entry of $(M-1)^dM^k$, by induction
on $d$. Take $d$ strictly larger than every entry degree and put $k=0$.
All the differences vanish, giving $(M-1)^d=0$.

Now suppose $\rho$ is a closed linear embedding and $\rho(x)-1$ is
nilpotent. `exists_polynomial_unipotent_family` with exponent one
interpolates the natural powers of $\rho(x)$ by an invertible polynomial
matrix. `exists_affinePoint_of_specializations` lifts it through $\rho$.
Indeed each specialization at a natural number is the image of $x^k$,
and a polynomial vanishing at all natural numbers vanishes identically
in characteristic zero. The lifted family specializes to $x^k$ by
injectivity. Applying an arbitrary representation gives another
polynomial matrix of powers, so the difference argument proves the
required nilpotence in that representation. The converse follows from
the definition of unipotence.

Finally `affineLinearEmbeddingStatement` supplies a closed embedding
over $F$. Base change to $K$ and precomposition by the inverse component
isomorphism give a closed embedding of $D$. In that representation the
matrix of the localized point is the entrywise image of the original
matrix. The field map preserves and reflects vanishing of each power
of the matrix minus the identity. The closed embedding criterion on
both sides finishes the proof.
