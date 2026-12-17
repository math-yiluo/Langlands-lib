# The lower grading bound in coinduction

Let $Z$ be the compact grading point of the character data. For a parabolic
pair module $W$, `Coinduced.HasCoefficientScalar` at $z$ means that applying
$Z$ to a coinduced vector and evaluating at one gives $z$ times its value
at one. Write $e$ for this evaluation. Assuming `HasRootGeometry`, the
following consequences describe the low end of the spectrum.

* `lower_eq_zero` proves that the sum of the eigenspaces of real part
  strictly less than $\operatorname{Re}z$ is zero.
* `eq_constants` proves that every eigenvector $f$ with eigenvalue of real
  part at most $\operatorname{Re}z$ equals `constants` applied to $e(f)$.

These results use the opposite coordinates of `VoganCoinducedConstants`.
The lemma `counit_detects` shows that an opposite-stable set in the kernel
of evaluation is zero. Indeed, if all its functions vanish on an argument
$b$, they also vanish on $ba$ for every $a$ in the opposite enveloping
algebra by induction on $a$. Starting at one and applying `ext_opposite`
proves the claim.

By complex conjugation the opposite nilradical is exactly the positive
part for $-Z$. Its generators of negative $Z$-degree lower eigenvalues by
the commutator identity. Thus the lower spectrum is stable under the
opposite nilradical, and evaluation kills it by the scalar hypothesis.
This proves the first result. For the second, applying any opposite
generator to $f$ lands in that zero space. The same generators kill
`constants` applied to $e(f)$. Their difference therefore belongs to the
opposite-stable set of vectors killed by evaluation and all opposite
generators, proving equality.
