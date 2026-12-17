# Constancy of δ on the normalization strata

B. C. Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS
111 (2010), Lemme 5.6.1 (printed p. 100); source
`ngo-2010-fundamental-lemma-published`:

> La fonction \(\tilde a\mapsto\delta(a)\) est constante sur chaque strate
> \(\tilde{\mathcal A}_\psi\) pour tout \(\psi\in\Psi\).

Here \(\tilde{\mathcal A}\) is the pointed base and the strata
\(\tilde{\mathcal A}_\psi\) are those of (5.3.3): over each of them the space
of simultaneous normalizations of the cameral curve becomes finite, surjective
and radicial.

This file states the lemma and does not prove it.

## Statement

`DeltaConstantOnStrataStatement` quantifies over the data of
`Langlands.Ngo.Hitchin.PointedStratificationStatement`: a field \(k\), a smooth
geometrically connected projective curve \(X\) over \(k\), a parameter scheme
\(A\) locally of finite type and quasi-compact over \(k\), a finite flat
surjective \(\pi:T\to C\) étale over the open `rs`, a finite étale group scheme
`Wₛ` acting on \(T\) with \(\pi\) invariant, a parameter `a : Parameter X C A`
and a mark `x : A ⟶ X`. It adds the data of `Langlands.Ngo.Hitchin.Delta`:
finite groups \(W\) and \(D\) with an action \(\varphi\) of \(D\) on \(W\), a
finite étale cover \(P\) of the curve with deck sections
`F : DeckSections P Wₛ φ`, and a finitely generated free \(\mathbb Z\)-module
\(L\) with an action \(\kappa\) of \(W\rtimes_\varphi D\). It assumes that
\(|W|\cdot|D|\) is nonzero in \(k\). With \(U\) = `regularBase X rs a` and
\(\Delta\) = `cameralDelta X rs a ρ π hπ P F κ`, it asserts:

1. `DeltaExtensionInvariant U.left Δ` (module `Langlands.Ngo.DeltaStrata`): the
   value of \(\Delta\) at a geometric point does not change under an extension
   of algebraically closed fields. Ngô uses this implicitly when he treats
   \(\delta\) as a function on the points of \(\tilde{\mathcal A}\).
2. For every scheme \(N\) with a morphism \(p:N\to U\) carrying a universal
   cameral normalization `M : CameralNormalization X (regularParameter X rs a) ρ π hπ p`
   (`M.IsUniversal`), every `RadicialStratification` \(S\) of the projection
   `(pointedNormalization X rs a π x p).hom` to the pointed base
   `pointedBase X rs a π x`, and every stratum \(i\), there is \(d\) such that
   `deltaAtPoint U.left Δ (forgetToRegular X rs a π x y) = d` for every point
   \(y\) of the pointed base with label \(i\).

The value at a point \(y\) of the pointed base is the value of \(\delta\) at its
image in \(U\) under `forgetToRegular`, which is Ngô's
\(\tilde a=(a,\tilde\infty)\mapsto\delta(a)\); `deltaAtPoint` evaluates at a
geometric point over the algebraic closure of the residue field, and by part 1
and `Langlands.Ngo.DeltaGeometricPointStatement` any geometric point over \(y\)
gives the same value.

## Comparison with the source

- Ngô assumes that the order of \(W\) is prime to the characteristic. Here
  \(|W|\cdot|D|\) is assumed invertible, because the invariants are taken under
  \(W\rtimes D\) on the split cameral curve and \(D\) is an arbitrary finite
  group acting on \(P\). When \(D\) is a group of automorphisms of a connected
  Dynkin diagram (of order \(1,2,3\) or \(6\)) and \(W\) is the corresponding
  Weyl group, \(|W|\) prime to the characteristic already implies this, since
  \(6\) divides \(|W|\) whenever such a diagram has an automorphism of order
  \(3\), and \(2\) divides every nontrivial Weyl group order.
- The statement is made for every radicial stratification of the projection,
  not only for the stratification constructed in (5.3.3); Ngô's proof uses
  only that the strata are irreducible and that the projection is finite,
  surjective and radicial over each of them.
- The data \(L,\kappa\) are arbitrary; Ngô's \(\delta\) is the case of the
  character lattice described in `Langlands.Ngo.Hitchin.Delta`. Ngô's proof
  works for any such representation: by Proposition 5.1.2, after the radicial
  base change the direct image of \(\xi_*\mathcal O/\mathcal O\) is a locally
  free module of finite type with an action of the finite group, whose order is
  invertible, so the invariants of its tensor product with
  \(\mathcal O\otimes\mathfrak t\) are locally free, of constant rank on the
  irreducible stratum.
