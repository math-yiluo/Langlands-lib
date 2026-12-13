# Whittaker coefficients of images of coinvariant relations

The module `KPCoinvariantWhittakerVanishing` shows that the Whittaker coefficient of an
automorphic function vanishes on the image of the coinvariant relations of a local unipotent
group, at the points where right translation by the relevant unipotent elements does not change
Whittaker coefficients. It is the linear-algebra step that turns a statement about a local Jacquet
module into a transformation law of global Whittaker coefficients, as in the proof of
Theorem II.3.1 b) of Kazhdan and Patterson (*Metaplectic forms*, Publ. Math. IHÉS 59, 1984,
pp. 130–131).

## Finitely many relations

For a representation \(\rho\) of a group \(G\) on \(V\) and a subgroup \(N\), the relations
\(V(N)\) (`Jacquet.relations`) are the span of the vectors \(\rho(n)y - y\), \(n \in N\).
`exists_finset_of_mem_relations` states that each \(x \in V(N)\) already lies in the span of the
\(\rho(n)y - y\) with \(n\) in a finite subset \(A \subseteq N\) (from
`Submodule.mem_span_finite_of_mem_span`).

`map_mem_span_rightTranslation_sub`: if a linear map \(T\) from \(V\) to functions on a group
\(X\) satisfies \(T(\rho(g)x) = R(j(g))\,T(x)\) for a homomorphism \(j : G \to X\), where \(R\)
is right translation (`Whittaker.rightTranslation`), then \(T\) maps the span of the
\(\rho(n)y - y\), \(n \in A\), into the span of the functions \(R(j(n))T(y) - T(y)\), \(n \in A\).

## Whittaker coefficients

Let \(E\) be a cover of \(\mathrm{GL}_r(\mathbb A_K)\) with a lift \(s\) of the rational points, a
unipotent lift family \(U\), a continuous compatible lift \(l\) of \(N(\mathbb A_K)\), and a
continuous additive character \(\psi\) of \(\mathbb A_K\) trivial on \(K\). Write \(W\varphi\)
for `borelWhittakerCoefficient U ψ φ`. On the continuous functions left invariant under \(s\)
(`continuousRationalInvariantFunctions`), \(W\) is linear (`borelWhittakerCoefficient_add`,
`borelWhittakerCoefficient_smul`, and here `borelWhittakerCoefficient_sub`).

* `borelWhittakerCoefficient_apply_eq_zero_of_mem_span`: if every function of a set \(S\) of
  such functions has \(W\varphi(g) = 0\) at a fixed point \(g\), then so does every function in
  the span of \(S\).
* `rightTranslation_mem_continuousRationalInvariantFunctions`: right translation preserves
  continuity and left invariance under \(s\).
* `exists_finset_borelWhittakerCoefficient_eq_zero`: let \(T\) map a representation \(\rho\) of
  \(G\) into continuous functions on \(E\) left invariant under \(s\), with
  \(T(\rho(g)x) = R(j(g))T(x)\) for \(j : G \to E\). For each \(x \in V(N)\) there is a finite
  \(A \subseteq N\) such that \(W(Tx)(g) = 0\) at every point \(g\) for which
  \(W(R(j(a))\varphi)(g) = W\varphi(g)\) for all \(a \in A\) and all continuous \(\varphi\) left
  invariant under \(s\).

The proof of the last statement combines the two parts: \(Tx\) lies in the span of the
\(R(j(a))T(y) - T(y)\), \(a \in A\), whose Whittaker coefficients vanish at \(g\) by linearity
and the hypothesis at \(g\).
