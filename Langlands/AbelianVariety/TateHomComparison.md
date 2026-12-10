# Integral Hom comparison for abelian varieties over a field

For abelian varieties \(A\) and \(B\) over any field, `homFiniteFree` transports finite freeness over \(\mathbb Z\) from `homFiniteFreeField` along `homAbelianSchemeEquiv`.

The map `tateHomComparison` extends the action of \(\operatorname{Hom}(A,B)\) on the integral Tate modules. It uses `homTateMap` on the associated abelian schemes, with the scalar extension of `homAbelianSchemeEquiv` on the source and conjugation by `tateModuleEquiv` on the target. Naturality in the bridge gives `tateHomComparison_tmul`, which sends \(a\otimes f\) to \(a\) times the Tate module map induced by \(f\).

For a prime \(\ell\) invertible in the field, `tateHomComparison_injective_torsionFree` applies `homTateInjective`. The source and target equivalences preserve injectivity. Surjectivity of the source equivalence allows the target equivalence to identify the two ranges and hence the two cokernels. The cokernel in the abelian scheme model is torsion-free, which gives the same property for the comparison on abelian varieties.

The map is the package version of the integral homomorphism comparison in Tate, *Endomorphisms of Abelian Varieties over Finite Fields*, Invent. Math. 2 (1966), §1, equation (1), pp. 134–135. The Lean proof transports the arbitrary-field scheme comparison through the Tate module bridge.

## Axiom check

```text
'Langlands.AbelianVariety.homFiniteFree' depends on axioms: [propext, Classical.choice, Quot.sound]
'Langlands.AbelianVariety.tateHomComparison_tmul' depends on axioms: [propext, Classical.choice, Quot.sound]
'Langlands.AbelianVariety.tateHomComparison_injective_torsionFree' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
