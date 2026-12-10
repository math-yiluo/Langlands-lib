# Tate's integral homomorphism theorem over a finite field

`tateTheorem` proves `TateTheoremStatement` at universe `u`. For abelian varieties \(A\) and \(B\) over a finite field and a prime \(\ell\) invertible in that field, it gives the \(\mathbb Z_\ell\)-linear equivalence from \(\mathbb Z_\ell\otimes_{\mathbb Z}\operatorname{Hom}(A,B)\) to the Galois-equivariant homomorphisms of the integral Tate modules. The equivalence sends \(1\otimes f\) to the Tate module map induced by \(f\).

The proof uses `homFiniteFreeField` to obtain finite free integral Hom and finite-dimensional rational endomorphism algebras. It chooses an auxiliary prime where the Frobenius minimal polynomial of \(A\times B\) splits. The mixed Hom dimension bound there follows from the equality of the rational Tate endomorphism image with the Frobenius centralizer of the product. A mixed intertwiner extends by a projection and inclusion, and composing the resulting endomorphisms with the other projection and inclusion recovers a mixed Hom preimage. The independence of the Galois intertwiner rank from the invertible prime transfers the bound to \(\ell\).

The pure tensor formula for `tateHomComparison` shows that its image lies in `tateModuleHomGal`. The ambient map is injective with torsion-free cokernel by `tateHomComparison_injective_torsionFree`. The equivariant comparison inherits injectivity, and the inclusion of `tateModuleHomGal` induces an embedding of the equivariant cokernel into the ambient cokernel. The rank bound makes the finite equivariant cokernel have rank zero. Since a finite torsion-free module over \(\mathbb Z_\ell\) is free, the cokernel is trivial. The resulting linear equivalence has the required formula by the pure tensor computation.

The splitting-prime argument and product reduction follow Tate, *Endomorphisms of Abelian Varieties over Finite Fields*, Invent. Math. 2 (1966), §§1–2, pp. 134–139. The integral step uses the separately proved saturation of the Tate comparison.

## Axiom check

```text
'_private.Langlands.AbelianVariety.FiniteField.TateTheoremProof.0.Langlands.AbelianVariety.finite_end0_field' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Langlands.AbelianVariety.FiniteField.TateTheoremProof.0.Langlands.AbelianVariety.tateComparison' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Langlands.AbelianVariety.FiniteField.TateTheoremProof.0.Langlands.AbelianVariety.surjective_of_torsionFree_quotient_of_finrank_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Langlands.AbelianVariety.FiniteField.TateTheoremProof.0.Langlands.AbelianVariety.tateComparison_bijective_of_finrank_le' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Langlands.AbelianVariety.tateTheorem' depends on axioms: [propext, Classical.choice, Quot.sound]
```
