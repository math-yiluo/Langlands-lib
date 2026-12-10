# Rational Tate endomorphisms at a splitting prime

`extendRationalTateEndAction_range_eq_centralizer_of_finiteField` proves that over a finite field, the image of the scalar-extended rational endomorphism algebra is the centralizer of Frobenius on the rational Tate module. The prime \(\ell\) is invertible in the field and the minimal polynomial of Frobenius splits over \(\mathbb Q_\ell\). The theorem assumes the rational endomorphism algebra is finite-dimensional. It implements the endomorphism step in Tate, *Endomorphisms of Abelian Varieties over Finite Fields*, Invent. Math. 2 (1966), §2, pp. 136–139.

An ample line bundle gives the alternating nondegenerate Weil form used in the proof. The Tate module comparison identifies Frobenius with the monodromy of arithmetic Frobenius, giving the similitude identity for this form. To apply Proposition 1 to a Frobenius-stable isotropic subspace, the proof first chooses a Frobenius-stable complement by semisimplicity. Projection along the complement commutes with Frobenius. The scalar extension comparison expresses the projection as a rational combination of Galois-equivariant integral operators, so it commutes with the Galois action. Its fixed subspace is therefore Galois-stable.

The finiteness hypothesis over the finite field at the degree of the ample bundle then lets Proposition 1 realize each such half-dimensional subspace as a range in the image algebra. The splitting-prime form of Proposition 2 identifies that algebra with the centralizer.

## Axiom check

```text
'_private.Langlands.AbelianVariety.FiniteField.TateFiniteFieldSurjectivity.0.Langlands.AbelianVariety.rationalTateFrobenius_eq_monodromy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Langlands.AbelianVariety.FiniteField.TateFiniteFieldSurjectivity.0.Langlands.AbelianVariety.rationalTateIntertwiner_commutes_galois' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Langlands.AbelianVariety.FiniteField.TateFiniteFieldSurjectivity.0.Langlands.AbelianVariety.rationalTateFrobenius_stable_galois' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Langlands.AbelianVariety.extendRationalTateEndAction_range_eq_centralizer_of_finiteField' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
