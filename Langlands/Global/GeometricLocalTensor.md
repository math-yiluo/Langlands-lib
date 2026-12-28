# Finite extensions in the geometric local tensor

Let \(K=F_v\) be a completion of a number field and \(L/K\) a finite
extension. `GeometricLocalTensor.embedding` chooses a \(K\)-algebra map
\[
L\longrightarrow K\otimes_F\overline F.
\]
This is the coefficient change needed to turn a closed point in a fiber
over \(K\) into a point over the geometric local tensor. There is no
compatibility requirement between the choices for different extensions.

At a finite place, `of_dense` embeds \(L\) in an algebraic closure of
\(K\) and chooses a primitive element. Approximate its monic minimal
polynomial by a monic polynomial \(g\) over \(F\) of the same degree.
The coefficient bound in `Arithmetic.KrasnerNeighborhood` ensures that
a root \(y\) of \(g\) generates the same intermediate field.

Let \(E/F\) be a splitting field of \(g\). In `of_generator`, separability
makes \(K\otimes_F E\) a reduced Artin algebra. In each residue field
the polynomial \(g\) splits, so the minimal polynomial of \(y\) over \(K\)
also splits. Thus \(K(y)\) maps into each residue field. `of_fieldFactors`
combines those maps using the product decomposition. Embedding \(E\) into
\(\overline F\) gives the required target.

At an infinite place embed \(L\) into \(\mathbb C\) over \(K\). At a complex
place identify \(\mathbb C\) with \(K\) and use the left inclusion. At a
real place extend the left inclusion to \(\mathbb C\) by sending \(i\) to
the image of a square root of \(-1\) in the right factor.
