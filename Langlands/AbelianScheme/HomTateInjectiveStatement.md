# Integral Hom comparison with Tate modules

For abelian schemes \(A\) and \(B\) over a field \(k\), take the integral
Tate modules at the point \(\operatorname{Spec}\overline{k}\to\operatorname{Spec} k\)
given by the algebraic closure in Lean. The linear map `homTateMap` has source
\(\mathbb Z_\ell\otimes_{\mathbb Z}\operatorname{Hom}_k(A,B)\) and target
\(\operatorname{Hom}_{\mathbb Z_\ell}(T_\ell A,T_\ell B)\).
The formula `homTateMap_tmul` identifies the image of \(a\otimes f\) with
\(a\) times the map induced by \(f\) on compatible torsion sections.

`Langlands.AbelianScheme.HomTateInjectiveStatement` asserts that for every
prime \(\ell\) nonzero in \(k\), this map is injective and its cokernel is
torsion-free over \(\mathbb Z_\ell\). Tate takes the algebraic closure and
writes map (1) with target the Hom module equivariant for
\(\operatorname{Gal}(\overline{k}/k)\) in
*Endomorphisms of Abelian Varieties over Finite Fields* (1966), §1, p. 134.
His Lemma 1 on p. 135 uses integral injectivity and torsion-freeness of
the cokernel. Prime-to-characteristic torsion is finite étale, so its
points over the separable and algebraic closures agree. The Galois-equivariant
Hom module is saturated in the full linear Hom module because it is the
common kernel of the linear maps expressing commutation with Galois.
The full Hom module is torsion-free since its values lie in a free Tate
module. These facts give the formulation with the full linear Hom module.

```text
'Langlands.AbelianScheme.homTateMap_tmul' depends on axioms: [propext, Classical.choice, Quot.sound]
```
