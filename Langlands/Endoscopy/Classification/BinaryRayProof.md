# Proof of trace recovery from a ray

`Langlands.Endoscopy.Classification.binaryRay` proves [`BinaryRayStatement`](BinaryRay.md).

`BinaryTrace.recover_zero` treats a linear functional $f$ on a finite-dimensional algebra and a unit $z$. The subspace of $y$ for which $f(yz^n)=0$ for every $n\geq 0$ is stable under right multiplication by $z$. This multiplication is injective, hence surjective on the subspace. Thus if $xz^N$ belongs to it, so does $x$. In `recover_traces` the algebra is a product of endomorphism algebras for the occurrence spaces and the comparison space, and the functional is the sum of the occurrence traces minus the comparison trace.

On the $K$-fixed vectors, the reflection operator is an involution. It preserves this space since inversion preserves $K$. It intertwines $t$ and $t^{-1}$ there. Cyclicity of trace and `BinaryTrace.torus_trace` show that averaging the two tests leaves each character value unchanged.

The full transfer hypothesis gives the ray hypothesis by choosing the identity direction. For the converse deduction about traces, [BinaryParameter](BinaryParameter.md) gives temperedness of the parameter, so the Arthur element is zero. Apply ECR1 at each available test and use the distribution formula to cancel the component index. The reflection calculation covers the averaged tests. Admissibility gives finite-dimensional fixed spaces at the common level. Apply `recover_traces` to their Weil actions through the torus and to the two-dimensional comparison action. This removes the threshold separately for each translate.

Finally the torus chart and the positive degree of the binary group give an abelian subgroup of index two. `BinaryTrace.line_of_trace` recovers the weights, and [BinaryCharacters](BinaryCharacters.md) gives the tempered tests on the same packet table.
