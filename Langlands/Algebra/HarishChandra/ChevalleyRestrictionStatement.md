# Homogeneous Chevalley restriction

The module `Langlands.Algebra.HarishChandra.ChevalleyRestrictionStatement`
defines `rootReflectionGroup` and states `ChevalleyRestrictionStatement`
in the namespace `Langlands.Algebra.HarishChandra`.

Let \(L\) be a finite-dimensional reductive Lie algebra over an algebraically
closed field \(k\) of characteristic zero, and let \(H\) be a Cartan
subalgebra. Here reductivity means that the solvable radical is the centre.
The group `rootReflectionGroup H` acts on \(H^*\). Its generators have the
form \(\lambda \mapsto \lambda-\lambda(h)\alpha\), where \(h=[e,f]\) for
opposite root vectors and \(\alpha(h)=2\).

Let \(\pi:L\to H\) be the identity on \(H\) and vanish on each nonzero root
space. The statement says that every degree-\(d\) element \(q\) of \(S(H)\)
whose evaluations on \(H^*\) are invariant under the root reflections is
the image of a degree-\(d\) element \(p\) of \(S(L)\) under \(S(\pi)\).
The lift \(p\) is killed by each derivation of \(S(L)\) induced by
\(\operatorname{ad}(x)\), for \(x\in L\). `SymmetricGrading.homogeneousSpan`
uses the spans of products of \(d\) linear generators, and
`SymmetricAlgebra.lift` supplies both the evaluations and \(S(\pi)\).

Humphreys proves surjectivity of restriction for invariant polynomial
functions on a semisimple Lie algebra in *Introduction to Lie Algebras
and Representation Theory* (1972), §23.1, printed pp. 126–128. In the
symmetric-algebra formulation, the Killing form identifies the duals of
the semisimple Lie algebra and its Cartan with the original spaces and
identifies restriction with the projection along the nonzero root
spaces. The central summand contributes the same symmetric-algebra factor
on each side and is fixed by the root reflections. See Wallach,
*Real Reductive Groups I* (1988), §3.1.3, printed p. 76, for the complex
reductive setting. Restriction and the adjoint derivations preserve
degree, so an invariant lift of a homogeneous polynomial can be taken
in its degree.
