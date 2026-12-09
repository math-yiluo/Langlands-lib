# Limits of lattice images

Let \(V\) be finite-dimensional over \(\mathbb Q_\ell\) and let \(L_n\) be a descending family of full \(\mathbb Z_\ell\)-lattices in \(V\). For a \(\mathbb Q_\ell\)-subspace \(E\) of the endomorphism space, `CofinalLatticeImages E L m` means that endomorphisms in \(E\) send \(L_m\) onto arbitrarily late members of the family. `exists_range_eq_span_iInf_of_latticeImages` shows that some endomorphism in \(E\) has range the rational span of \(\bigcap_n L_n\).

The proof equips \(V\) with the norm induced by a basis. Each lattice is compact because a lattice basis expresses it as the continuous image of a finite power of \(\mathbb Z_\ell\). The basis of \(L_m\) extends to a rational basis of \(V\). Evaluating an endomorphism at that basis identifies the endomorphisms that send \(L_m\) into itself with a finite product of copies of \(L_m\). The proof uses the continuous inverse to this coordinate map to obtain a compact set of endomorphisms.

Choose endomorphisms in \(E\) sending \(L_m\) onto \(L_{j(n)}\) with \(j(n)\ge m+n\), then take a convergent subsequence in the compact set. Its limit lies in \(E\) by finite-dimensional closedness. Each fixed lattice \(L_i\) is closed and contains the images of every element of \(L_m\) along a tail of the subsequence. Thus the limit maps \(L_m\) into the intersection. For an element of the intersection, choose a preimage in \(L_m\) under each endomorphism in the subsequence. Take a further subsequence along which these preimages converge. Joint continuity of evaluation shows that the limit endomorphism takes the limit preimage to the chosen element. Taking the rational span gives the range.

This is the compactness argument in Tate, *Endomorphisms of Abelian Varieties over Finite Fields*, Invent. Math. 2 (1966), §2, Proposition 1, pp. 136–137. The lattice statement uses the image and intersection properties independently of the abelian varieties realizing those lattices.

## Axiom check

```text
'_private.Langlands.AbelianVariety.FiniteField.TateLatticeLimit.0.Langlands.AbelianVariety.isCompact_padicLattice' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Langlands.AbelianVariety.exists_range_eq_span_iInf_of_latticeImages' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
