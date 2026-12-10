# Ranges from Galois-stable isotropic Tate subspaces

`exists_tateRange_of_isotropic` proves Tate's Proposition 1 for a \(g\)-dimensional abelian scheme \(A\) over a field \(k\) and a prime \(\ell\) invertible in \(k\). The theorem uses an ample line bundle on \(A\) over \(k\), a duality witness with its prerequisites, and the finite Weil transition statement. These data give the Weil form and the degree index at which Tate's finiteness hypothesis is assumed. A Galois-stable isotropic subspace of dimension \(g\) is the range of an operator in any \(\mathbb Q_\ell\)-linear subspace containing the Tate actions of all \(k\)-endomorphisms of \(A\). One such subspace is the image of \(\mathbb Q_\ell\otimes_{\mathbb Q}\operatorname{End}^0_k(A)\). See Tate, *Endomorphisms of Abelian Varieties over Finite Fields*, Invent. Math. 2 (1966), §2, pp. 136–137.

At the geometric point \(\operatorname{Spec}\overline{k}\), the integral Tate module \(T\) embeds as a lattice in the rational Tate module \(V\). Write \(U\subset V\) for the isotropic subspace and \(I\) for its intersection with \(T\). The reductions of \(I\) at level \(\ell^n\) have order \((\ell^n)^g\) and are isotropic for the finite Weil form. Realizing them by quotients gives reverse isogenies \(B_n\to A\) whose Tate images are \(I+\ell^nT\). The descended polarizations have the original degree, and the reverse isogenies have \(\ell\)-power degree. The finiteness hypothesis supplies a cofinal set of indices for which the \(B_n\) are mutually isomorphic.

Fix one such index \(m\). Composing the quotient \(A\to B_m\), an isomorphism \(B_m\to B_n\), and the reverse isogeny \(B_n\to A\) gives an endomorphism. Its rational Tate action scaled by \(\ell^{-m}\) sends the lattice at \(m\) onto the lattice at \(n\), since the composite of the reverse map and quotient at \(m\) is multiplication by \(\ell^m\) on \(B_m\). The lattice compactness theorem gives a linear operator in the chosen subspace with range the rational span of the intersection of the lattices. The intersection is the image of \(I\), whose span is \(U\).

## Axiom check

```text
'_private.Langlands.AbelianVariety.FiniteField.TateLagrangianRanges.0.Langlands.AbelianVariety.range_pow_lsmul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Langlands.AbelianVariety.FiniteField.TateLagrangianRanges.0.Langlands.AbelianVariety.image_rationalMap_eq_of_quotientIso' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Langlands.AbelianVariety.exists_tateRange_of_isotropic' depends on axioms: [propext, Classical.choice, Quot.sound]
```
