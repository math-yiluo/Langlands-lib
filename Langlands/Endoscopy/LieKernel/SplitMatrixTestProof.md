# Split regular pairs and the existence of a trace-pairing kernel

`splitMatrixTest` proves [SplitMatrixTestStatement](SplitMatrixTest.md).
Fix a characteristic-zero nonarchimedean local field, a unitary additive
character $\psi$ and any ambient Haar measure on $\mathrm{GL}_2$.
The [trace pairing](SplitMatrixCoordinates.md) is invariant, symmetric and
nondegenerate. Since $\mathrm{GL}_2$ is connected reductive,
[`orbitMeasures`](OrbitMeasuresProof.md) supplies coherent orbital measures
for this pairing and the given Haar measure. Applying
[`kernelExistence`](ExistenceProof.md) to these measures gives the coefficient
function and the kernel identities. The resulting kernel uses the given
Haar measure by construction, and `tracePairing_form` identifies its bilinear
form with $(X,Y)\mapsto\operatorname{tr}(XY)$.

The second conjunct follows from
[`splitMatrixEvaluation`](SplitMatrixEvaluationProof.md). For $a\ne b$ the
diagonal element with entries $a,b$ is regular, with Weyl order two and
discriminant factor $|a-b|_F$ in the residue normalization. For $c\ne d$
the value on the pair of diagonal elements is
$$
\psi(ac+bd)+\psi(ad+bc).
$$
This evaluation holds for every normalized kernel with the trace form,
independently of the choice of coherent measures in the construction.
