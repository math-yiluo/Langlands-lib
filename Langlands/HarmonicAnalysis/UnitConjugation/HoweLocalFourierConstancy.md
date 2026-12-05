# Uniform local equality of Fourier evaluations

`HoweLocalFourierConstancyStatement` gives the uniformity step of
Harish-Chandra's Corollary 1.3 in *Admissible invariant distributions
on reductive \(p\)-adic groups*, §1.1, printed pp. 5–6. The setting
is a finite-dimensional semisimple associative algebra \(A\) over a
characteristic-zero nonarchimedean local field \(F\), with independent
universes for \(F\) and \(A\). The algebra has its module topology and
Borel \(\sigma\)-algebra, and invariance is under conjugation by
\(A^\times\). The Fourier transform uses a nontrivial continuous unitary
additive character of \(F\), a symmetric nondegenerate \(F\)-bilinear
form on \(A\), and a regular additive Haar measure on \(A\).

Assume `LieAlgebraHoweFinitenessStatement`. For a fixed compact \(\omega\),
let \(T_i\) eventually lie in \(J(\omega)\), the space of invariant
distributions supported in the closure of the conjugation saturation of
\(\omega\). Suppose \(T_0\in J(\omega)\) and that \(T_i(f)=T_0(f)\)
eventually along a parameter filter for each test \(f\). For each compact
\(K\), the Fourier transforms \(\widehat T_i\) and \(\widehat T_0\)
agree eventually on every test supported in \(K\), with one event for
all such tests.

The open additive subgroup \(L=K^\perp\) fixes the Fourier transform
of every test supported in \(K\), since translation by \(L\) multiplies
the Fourier kernel by one on \(K\). Howe's finiteness theorem gives a
finite-dimensional space \(W\) of restrictions of \(J(\omega)\) to
the \(L\)-invariant tests. Evaluations on finitely many of these tests
span all test evaluations on \(W\). Intersecting the events for those
finitely many evaluations gives equality of the two restrictions.

`eventually_eq_fourier_of_finiteDimensional_restriction` uses this
argument with an arbitrary subspace of distributions whose restriction
image on the \(K^\perp\)-invariant tests is finite-dimensional. It
applies to subgroup-invariant distributions when they satisfy the
corresponding finiteness bound.

For a family of regular orbital distributions, this argument applies
once they are supported in the closure of the conjugation saturation
of one compact set and each test has locally constant orbital
evaluation in the chosen parameter family.
