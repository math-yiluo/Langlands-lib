# From density off the central nilpotent set to density under the induction hypothesis

`lieAlgebraCentralNilpotentDensityReduction` derives the central-translate form
of Harish-Chandra's Lemma 3.12 from Corollary 3.10 for \(\mathrm{GL}_1(A)\).
The argument uses the trace-form decomposition \(A=\mathfrak z\oplus V\),
where \(\mathfrak z\) is the center and \(V=\mathfrak z^\perp\) contains the
nilpotent cone. Conjugation acts trivially on \(\mathfrak z\).

`exists_test_vanishing_on_central_nilpotents_of_subgroup` carries out the
coinvariant part of the proof for an arbitrary subgroup \(\Gamma\) of
\(A^\times\). In the argument below the conjugation differences use elements
of \(\Gamma\), and invariance refers to conjugation by \(\Gamma\).

For each sampled \(z\in\mathfrak z\), the slice \(Y\mapsto f(z+Y)\) is
annihilated by every invariant distribution on \(V\) supported on the
nilpotent cone. Indeed, composing such a distribution with the slice map
gives an invariant distribution on \(A\) supported on \(z+\mathcal N\).
In the test space on \(V\), take the sum of the span of conjugation
differences and the subspace of tests vanishing on \(\mathcal N\). Its
annihilator consists of invariant distributions supported on the cone.
Algebraic dual separation therefore expresses each sampled slice as a
sum of a conjugation-difference term and a test vanishing on the cone.

A finite tensor expansion of \(f\) uses actual slices at finitely many \(z\).
Replacing these slices by their cone-vanishing terms gives \(g\), which
vanishes on every translate \(z+\mathcal N\) and has the same values as
\(f\) on all invariant distributions. Specializing to the full unit group
preserves the regular orbital integrals, since the compatible quotient
measures are right invariant. The off-cone hypothesis then gives
\(T(g)=0\), and hence \(T(f)=0\).

The source is Harish-Chandra, *Admissible invariant distributions on reductive
p-adic groups* (AMS, 1999), Corollary 3.10 and Lemmas 3.12–3.14, printed
pp. 25–27. The proof here uses algebraic duality on the product of the center
and its trace complement in place of the orbit-by-orbit removal argument
of Lemmas 3.13–3.14.
