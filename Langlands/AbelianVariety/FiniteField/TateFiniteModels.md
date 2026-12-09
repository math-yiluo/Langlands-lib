# Tate's finiteness hypothesis over a finite field

`TateFinitenessHypothesis P A d ℓ` asserts that a finite set of abelian schemes over the base field represents the isomorphism classes of those \(B\) having a polarization of degree \(d^2\) and an isogeny \(B\to A\) of degree a power of \(\ell\). The isogeny degree is expressed by the fiber ranks over \(A\). This is Tate's hypothesis in *Endomorphisms of Abelian Varieties over Finite Fields*, Invent. Math. 2 (1966), §2, p. 136.

For fixed dimension and positive degree index, `exists_finset_polarizable` takes the finite quotient of polarized data by polarized isomorphism, using trivial level structure. It takes the underlying abelian scheme of each representative. Each admissible scheme is isomorphic to the underlying scheme from its polarized class. `tateFinitenessHypothesis_of_finiteField` applies this result because a finite flat isogeny preserves relative dimension.

## Axiom check

```text
'Langlands.AbelianScheme.PolarizedFiniteLevel.exists_finset_polarizable' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Langlands.AbelianScheme.PolarizedFiniteLevel.tateFinitenessHypothesis_of_finiteField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
