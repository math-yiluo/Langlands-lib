# Homogeneity of nilpotent subgroup orbital integrals

`LieAlgebraSubgroupNilpotentOrbitalHomogeneityStatement` concerns a
finite-dimensional semisimple algebra \(A\) over a nonarchimedean local field
\(F\) of characteristic zero, with independent universes for \(A\) and \(F\).
Let \(\Gamma\) be an open normal subgroup of finite index \(m\) in \(A^\times\).
For a nilpotent \(N\) and a compatible quotient measure with absolutely
convergent orbital integrals, write \(\mu_{N,\Gamma}\) for the orbital
distribution restricted to the subgroup orbit. For \(t\in F^\times\) and a
Schwartz–Bruhat test \(f\), the theorem
`lieAlgebraSubgroupNilpotentOrbitalHomogeneity` proves

\[
\mu_{N,\Gamma}(f_{(t^m)^2}) = |t^m|^{d}\mu_{N,\Gamma}(f),\qquad
f_s(X)=f(s^{-1}X),\qquad d=\dim_F A-\dim_F C_A(N).
\]

Here \(|\cdot|\) is the additive Haar modulus of \(F\), and \(C_A(N)\) is
the associative centralizer. The identity is a subgroup consequence of the
square-dilation argument in Harish-Chandra, *Admissible invariant distributions
on reductive p-adic groups* (1999), Lemma 3.2, printed pp. 18–19.
The proof uses `nilpotentScalarConjugation` to choose \(u\in A^\times\) scaling
\(N\) by \(t^2\). The power \(u^m\) lies in \(\Gamma\) by
`Subgroup.pow_index_mem` and scales \(N\) by \((t^m)^2\).
`subgroupNilpotentOrbitalHomogeneityOfConjugator` then computes the change
of measure on the subgroup orbit.
