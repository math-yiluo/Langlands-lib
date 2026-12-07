# Monic annihilation of compact-finite vectors in an invariant subspace

The module `Langlands.Representation.Archimedean.SubmoduleCompactPolynomialAnnihilation` is
about a representation \(\pi\) of a topological group \(G\) by bounded operators on a complex
normed space \(E\), and a subgroup \(K\). An operator commuting with \(K\) acts on a space of
\(K\)-intertwiners. When that space is finite-dimensional, the Cayley–Hamilton theorem gives a
monic polynomial that annihilates the operator on every \(K\)-finite vector. Here the operator
is defined only on a \(K\)-stable subspace \(W\), not on all of \(E\).

## Declarations

- `intertwinersIntoSubmodule π K W d τ`: the linear maps \(T:\mathbb C^d\to W\) with
  \(T(\tau(k)x)=\pi(k)T(x)\) for all \(k\in K\), where \(\tau\) is a matrix representation of
  \(K\).
- `finiteDimensional_intertwinersIntoSubmodule`: if \(\pi\) is admissible for \(K\)
  (`IsAdmissible π K`) and \(\tau\) is continuous, this space is finite-dimensional. Composing
  with the inclusion \(W\subseteq E\) embeds it in the Banach intertwiners `intertwiners π K d τ`.
- `exists_monic_aeval_eq_zero_of_isFiniteVector_submodule` (main theorem). Let \(\pi\) be
  continuous and admissible for \(K\), \(W\) a \(K\)-stable subspace and \(\Omega\) a linear
  operator on \(W\) commuting with the action of \(K\). Then every \(w\in W\) whose \(K\)-orbit
  spans a finite-dimensional space is killed by \(p(\Omega)\) for some monic polynomial \(p\).

## Proof of the main theorem

Let \(S\) be the span of the \(K\)-orbit of \(w\), of dimension \(d\), with basis \(b\). Let
\(\tau\) be the matrices of \(K\) on \(S\) (`Langlands.KFiniteDual.subMatrix`), which are
continuous since \(\pi\) is. As \(S\subseteq W\), the coordinate inverse
\(T_0:\mathbb C^d\to S\subseteq W\) belongs to \(Q=\)`intertwinersIntoSubmodule π K W d τ`.
Postcomposition \(T\mapsto\Omega\circ T\) preserves \(Q\) because \(\Omega\) commutes with \(K\).
Since \(Q\) is finite-dimensional, the Cayley–Hamilton theorem
(`LinearMap.exists_monic_and_aeval_eq_zero`) gives a monic \(p\) with \(p(\Omega\circ-)=0\) on
\(Q\). Evaluation at the coordinate vector of \(w\) intertwines postcomposition by \(\Omega\)
with \(\Omega\) (`Langlands.Automorphic.map_aeval_apply`), and takes \(T_0\) to \(w\). So
\(p(\Omega)w=0\).

This is the argument of `SmoothCompactPolynomialAnnihilation`, with intertwiners into the
subspace \(W\) in place of the smooth vectors.
