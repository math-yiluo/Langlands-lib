# Reduction and intersection of prime Tate lattices

Let \(T\) be a finite \(\mathbb Z_\ell\)-module and let \(i\colon T\to V\) be the localization map to a \(\mathbb Q_\ell\)-module. For a rational subspace \(W\) of \(V\), `integralIntersection i W` is \(i^{-1}(W)\). When \(i\) is injective, this is \(T\cap W\) under \(i\).

`span_integralIntersection` shows that the image of \(i^{-1}(W)\) spans \(W\), by clearing the denominator of each vector of \(W\). In `finrank_integralIntersection`, this image is a lattice in \(W\), so its integral rank is the dimension of \(W\).

`natCard_range_of_ker_eq_pow_smul_top` computes the order of the image of a linear map on a finite free module with kernel equal to the \(\ell^n\)-multiple of that module. In basis coordinates this kernel agrees with that of coordinatewise reduction in \(\mathbb Z/\ell^n\mathbb Z\), giving order \((\ell^n)^r\) for rank \(r\). For `natCard_map_integralIntersection`, take \(T\) finite and torsion-free, an injective localization map \(i\), and a linear map \(f\) with kernel \(\ell^n T\). If a nonzero scalar multiple of \(i(x)\) belongs to \(W\), so does \(i(x)\). Thus the restriction of \(f\) to \(i^{-1}(W)\) has kernel \(\ell^n i^{-1}(W)\), and its image has order \((\ell^n)^{\dim W}\).

`iInf_integralIntersection_sup_pow_smul` shows that the intersection of \(i^{-1}(W)+\ell^n T\) over all \(n\) is \(i^{-1}(W)\). The image of \(T\) in \(V/W\) is finite and torsion-free over \(\mathbb Z_\ell\), so it is free. In its basis coordinates an element divisible by every \(\ell^n\) is zero, since all its finite reductions vanish.

The order and intersection computations are used for \(X_n=(T\cap W)+\ell^n T\) in Tate, *Endomorphisms of Abelian Varieties over Finite Fields*, Invent. Math. 2 (1966), §2, Proposition 1, pp. 136–137.

## Axiom check

```text
'Langlands.AbelianVariety.natCard_range_of_ker_eq_pow_smul_top' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Langlands.AbelianVariety.integralIntersection' depends on axioms: [propext, Classical.choice, Quot.sound]
'Langlands.AbelianVariety.span_integralIntersection' depends on axioms: [propext, Classical.choice, Quot.sound]
'Langlands.AbelianVariety.finrank_integralIntersection' depends on axioms: [propext, Classical.choice, Quot.sound]
'Langlands.AbelianVariety.natCard_map_integralIntersection' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Langlands.AbelianVariety.FiniteField.TateLatticeReduction.0.Langlands.AbelianVariety.eq_zero_of_mem_all_pow_smul' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Langlands.AbelianVariety.iInf_integralIntersection_sup_pow_smul' depends on axioms: [propext, Classical.choice, Quot.sound]
```
