# Root block vector coordinates under field extension

## Setting

Let \(k\) be a field, \(G\) a smooth affine group over \(k\), \(i\colon S\to G\)
a split torus and \(a\neq 0\) a character of \(S\) such that \(2a\) has no
higher roots (`HasNoHigherRoots i (2 • a)`). For a \(k\)-algebra \(A\), a
dual-number test \(f\colon k[\varepsilon]\to A\) and a point \(t\in S(A)\)
with \(a(t)=f(1+\varepsilon)\), the Library's
`IsTorusCommutatorTangent i a N v X` (module
`GroupScheme/Rational/RootPointLieTorusCommutator`) says that the commutator
\(t\,v\,t^{-1}v^{-1}\) agrees with the image of the tangent vector \(X\)
under \(f\), modulo the subgroup functor \(N\). A block vector coordinate
(`IsBlockVectorLie i a R θ`, module `UnramifiedRootBlockCoordinates`) is a map
\(\theta\colon G(k)\to\operatorname{Lie}(G)\) that is additive on the root
group \(U_a(k)\), vanishes exactly on \(U_{2a}(k)\) there, and sends each
\(g\in U_a(k)\) to a vector of the weight space \(\mathfrak g_a\) satisfying the
commutator condition for \(g\) modulo \(U_{2a}\). For a field extension
\(K/k\) write \(S_K\), \(G_K\), \(i_K\), \(a_K\) for the base changes,
\(g\mapsto g_K\) for `rationalExtend k K G` and \(X\mapsto X_K\) for
`GenericLie.baseChangeMap R R' K G`.

## Main statement

`MultipliableRootHomCommutesStatement` concerns two non-archimedean local
fields \(F\) and \(L\) with maximal unramified extensions \(K_F\), \(K_L\) and
valuation rings \(O_F\), \(O_L\), groups \(H\) over \(K_F\) and \(H'\) over
\(K_L\) with building data \(B\) and \(C\) (`MaximalUnramified.BuildingData`)
whose centralizers are tori, apartment points \(x\) and \(y\), a group
homomorphism \(P\colon H(K_F)\to H'(K_L)\), an additive map
\(d\colon\operatorname{Lie}(H)\to\operatorname{Lie}(H')\), and indivisible
roots \(a\) of \(B\) and \(a'\) of \(C\) such that \(2a\) and \(2a'\) are roots.
Assume:

- for all block vector coordinates \(\theta\) for \(a\) and \(\theta'\) for
  \(a'\) and every \(v\in U_a(K_F)\), \(d(\theta(v))=\theta'(P v)\);
- for every \(w\in U_{2a}(K_F)\), \(d\) carries the doubled-root vector
  coordinate of \(w\) (`B.moyPrasadDoubleVectorLie a w`, the root vector
  coordinate for \(2a\)) to that of \(P w\) for \(2a'\);
- the depths satisfy \(r\le s\le 2r\) and \(n\le m\le 2n\);
- \(P\) maps the depth-\(r\) filtrations of \(a\) and of \(2a\) at \(x\)
  (`B.filtration x a r`, `B.filtration x (2 • a) r`) into the depth-\(n\)
  filtrations of \(a'\) and of \(2a'\) at \(y\);
- \(d\) maps the depth-\(s\) part of the root block of \(a\) in the Lie
  lattice (`B.moyPrasadRootBlockLie hT x a s`) into the depth-\(m\) part of the
  root block of \(a'\).

Then for all comparisons \(\rho\) on the root block of \(a\) at \((r,s)\) and
\(\rho'\) on the root block of \(a'\) at \((n,m)\) that are the specified ones
(`IsMoyPrasadRootHom`), `MoyPrasadHom.Commutes P d ρ ρ'` holds: whenever
\(g'=P(g)\), \(Y=d(X)\) and \(\rho(g)=[X]\), also \(\rho'(g')=[Y]\). The
theorem `multipliableRootHomCommutes` proves the statement for every universe
`u`.

## Further declarations

- `RelativeRoot.IsTorusCommutatorTangent.fieldExtend`: if \(X\) satisfies the
  commutator condition for \(v\) and \(a\) modulo \(N\), then \(X_K\) (the
  dual-number extension `Lie.kernelFieldExtension`) satisfies it for \(v_K\)
  and \(a_K\) modulo the base-changed subgroup functor \(N_K\).
- `IsBlockVectorLie.eq_of_mem_rootGroupPoints`: two block vector coordinates
  agree on \(U_a(k)\).
- `IsBlockVectorLie.baseChangeMap_eq`: for block vector coordinates \(\theta\)
  for \(a\) over \(k\) and \(\theta'\) for \(a_K\) over \(K\) and
  \(v\in U_a(k)\), \(\theta(v)_K=\theta'(v_K)\).
- `MaximalUnramified.BuildingData.blockVector_add_doubleVector_mem`: for a
  multipliable indivisible root \(a\), any block vector coordinate \(\theta\),
  \(v\) in the depth-\(r\) filtration of \(a\) and \(w\) in the depth-\(r\)
  filtration of \(2a\), the vector \(\theta(v)\) plus the doubled-root vector
  coordinate of \(w\) lies in the depth-\(r\) root block of the Lie lattice.
- `MaximalUnramified.BuildingData.moyPrasadRootHom_commutes_of_multipliable`:
  the main statement in section form.

## Proof

*Commutator condition.* A test \((A,f,t)\) over \(K\) gives a test over
\(k\): \(A\) becomes a \(k\)-algebra through \(K\), \(f\) is composed with the
coefficient map \(k[\varepsilon]\to K[\varepsilon]\), and \(t\) is read as a
point of \(S\) by `Lie.affineBaseChangeEquiv`; the character values agree
(`Lie.characterValue_baseChange`). Under `Lie.affineBaseChangeEquiv` the
upstairs commutator element becomes the downstairs one
(`Lie.affineBaseChangeEquiv_target`, `affineBaseChangeEquiv_rationalExtend`,
and the definition of `Lie.kernelFieldExtension`), and membership in \(N_K\)
is membership in \(N\) of the base-changed point
(`SubgroupFunctor.mem_baseChange`).

*Block vectors.* The Library's `IsTorusCommutatorTangent.eq_of_double` says
that a weight-\(a\) vector is determined by its commutator condition modulo
\(U_{2a}\). This gives uniqueness on \(U_a(k)\). For the base change,
\(\theta(v)_K\) lies in \(\mathfrak g_{a_K}\) (`weightSpace_baseChange_mem`,
`Lie.schemeScalarExtension_one_tmul`) and satisfies the commutator condition
for \(v_K\) modulo \((U_{2a})_K=U_{2a_K}\) (`subgroup_baseChange`), as does
\(\theta'(v_K)\).

*Lattice membership.* `exists_moyPrasadUnitaryChart` and
`exists_moyPrasadRootHom_on_products` provide one block vector coordinate
\(\theta_0\) with the membership; any other \(\theta\) agrees with
\(\theta_0\) on \(v\in U_a(K_F)\).

*Root blocks.* A point \(g\) of the root block lies in the filtration block
(`rootBlockSubgroup_eq_filtrationBlockSubgroup`), so \(g=vw\) with \(v\) in
the depth-\(r\) filtration of \(a\) and \(w\) in that of \(2a\)
(`doubleFiltration_of_mem`). By the Library's
`moyPrasadRootHom_apply_of_multipliable`, \(\rho(g)\) is the class of
\(Z=\theta(v)+\theta_W(w)\) for some block vector coordinate \(\theta\), and
\(\rho'(g')\), with \(g'=P(v)P(w)\), is the class of
\(Z'=\theta'(Pv)+\theta'_W(Pw)\). From \(\rho(g)=[X]\), \(Z-X\) lies in the
depth-\(s\) block lattice. The first two hypotheses give \(d(Z)=Z'\), so
\(d(Z-X)=Z'-Y\) lies in the depth-\(m\) block lattice and
\(\rho'(g')=[Y]\).

## Sources

The specified root-block comparisons are those of Kaletha–Prasad, *Bruhat–Tits
Theory: A New Approach* (2023), used in the proof of Theorem 13.5.1. For
multipliable roots they come from the unitary coordinates of Construction
2.9.16 and Appendix C with the correction of (C.4.1) and Lemma C.4.2, and from
Proposition A.5.19. The Library's `moyPrasadRootHom_apply_of_multipliable`
gives the product form used here. The compatibility with scalar extension
proved here is not stated in the book. It is derived from that form and from
the commutator characterization of the root coordinates.
