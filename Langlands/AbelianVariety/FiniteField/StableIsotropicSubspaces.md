# Invariant isotropic subspaces of a split similitude

Let \(V\) be a \(2g\)-dimensional vector space with nondegenerate
alternating form \(B\), and let \(a\) be a semisimple operator whose
eigenspaces span \(V\). Assume \(B(ax,ay)=qB(x,y)\) with \(q\ne0\).
`StableLagrangianRanges a B g E` says that each \(a\)-invariant isotropic
subspace of dimension \(g\) is the range of an element of the operator
algebra \(E\).

`preserves_isotropic_of_preserves_lagrangian` uses descending induction
on the dimension of an invariant isotropic subspace \(W\). The
nonzero similitude factor and nondegeneracy imply that \(a\) is
injective. Its restriction to \(W\) is then surjective, which makes the
orthogonal complement \(W^\perp\) invariant as well. If \(\dim W<g\),
semisimplicity gives an invariant complement to \(W\) in \(W^\perp\)
of dimension \(2(g-\dim W)\). The invariant complement is spanned by
its intersections with the eigenspaces of \(a\). Choose two distinct
eigenlines in it and add each to \(W\). The resulting subspaces are
invariant and isotropic, and their intersection is \(W\). Thus every
operator preserving the invariant Lagrangians also preserves \(W\).

An operator commuting with \(E\) preserves the ranges of its elements,
so under `StableLagrangianRanges` it preserves every invariant
isotropic subspace. This includes every eigenline. Its restriction to
each eigenspace therefore acts by a scalar. Every operator commuting
with \(a\) preserves the eigenspaces, so it commutes with the whole
centralizer of \(E\). If \(E\) is semisimple as a ring, Jacobson
density identifies its bicommutant with \(E\) by evaluating on a finite
basis of \(V\). This yields `centralizer_le_of_stableLagrangianRanges`.

The argument is the linear-algebra part of Tate's Proposition 2,
*Endomorphisms of abelian varieties over finite fields*, Invent. Math. 2
(1966), §2, printed pp. 137–138. [Published article](https://doi.org/10.1007/BF01404549)

## Axiom audit

```text
'_private.Langlands.AbelianVariety.FiniteField.StableIsotropicSubspaces.0.Langlands.AbelianVariety.orthogonal_invariant' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Langlands.AbelianVariety.FiniteField.StableIsotropicSubspaces.0.Langlands.AbelianVariety.sup_span_isotropic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Langlands.AbelianVariety.FiniteField.StableIsotropicSubspaces.0.Langlands.AbelianVariety.span_invariant_of_mem_eigenspace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Langlands.AbelianVariety.FiniteField.StableIsotropicSubspaces.0.Langlands.AbelianVariety.exists_eigenvector_outside' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Langlands.AbelianVariety.FiniteField.StableIsotropicSubspaces.0.Langlands.AbelianVariety.finrank_le_of_isotropic' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Langlands.AbelianVariety.FiniteField.StableIsotropicSubspaces.0.Langlands.AbelianVariety.exists_isotropic_extensions' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Langlands.AbelianVariety.preserves_isotropic_of_preserves_lagrangian' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Langlands.AbelianVariety.FiniteField.StableIsotropicSubspaces.0.Langlands.AbelianVariety.scalar_on_eigenspace' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Langlands.AbelianVariety.FiniteField.StableIsotropicSubspaces.0.Langlands.AbelianVariety.centralizer_centralizer_eq' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Langlands.AbelianVariety.centralizer_le_of_stableLagrangianRanges' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
