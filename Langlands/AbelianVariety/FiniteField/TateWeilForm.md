# The scalar Weil form and finite prime Tate levels

The geometric point is \(\operatorname{Spec}(\overline{k})\), where \(\overline{k}\) is the algebraic closure of the base field. The construction takes a `DualWitness` for \(A\), the Picard `Prerequisites` for its dual and Weil pairing, and a `RelativeFiniteWeilTransitionStatement` for compatibility across the finite levels. For a map \(\lambda\colon A\to A^\vee\) to this dual, `tateFiniteWeilForm` pairs \(x\) with \(\lambda(y)\) at each finite level. For a prime invertible in \(k\), `tateRationalWeilForm` uses the rational Weil pairing along the same map and chooses a basis of the geometric prime-adic twist. For a polarization, alternation and nondegeneracy pass to the scalar form by the linear equivalence of the twist with the coefficient field.

The scalar form vanishes on rationalized integral vectors only if their integral Weil value vanishes. The integral twist is free of rank one and its map to the rational twist is injective. The coordinates of the integral pairing are the finite Weil pairings, which gives `tateFiniteWeilForm_eq_zero_of_tateRationalWeilForm_eq_zero`. This transfers the isotropy condition in Tate's rational Tate space to the finite subgroup in *Endomorphisms of Abelian Varieties over Finite Fields*, Invent. Math. 2 (1966), §2, Proposition 1, pp. 136–137.

`tateRationalWeilForm_monodromy_similitude` uses equivariance of the finite Weil pairing under geometric transport. The map to the dual commutes with monodromy. Equality at each prime-power level gives equivariance on the inverse limit, and the formula on pure tensors gives equivariance on the rational Tate module. On the rank-one rational twist, the monodromy automorphism acts in scalar coordinates by multiplication by its value at \(1\), which is nonzero. Tate uses the similitude property for the full Galois action in Proposition 2 to show that orthogonal complements of stable subspaces are stable, pp. 137–138. The discussion following Proposition 2 specializes the action to Frobenius over a finite field.

## Axiom check

```text
'Langlands.AbelianVariety.tateFiniteWeilForm' depends on axioms: [propext, Classical.choice, Quot.sound]
'Langlands.AbelianVariety.tateRationalWeilForm' depends on axioms: [propext, Classical.choice, Quot.sound]
'Langlands.AbelianVariety.tateRationalWeilForm_properties' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Langlands.AbelianVariety.FiniteField.TateWeilForm.0.Langlands.AbelianVariety.evaluation_intPair' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Langlands.AbelianVariety.tateFiniteWeilForm_eq_zero_of_tateRationalWeilForm_eq_zero' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Langlands.AbelianVariety.FiniteField.TateWeilForm.0.Langlands.AbelianVariety.tateWeilOrder_isUnit' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Langlands.AbelianVariety.FiniteField.TateWeilForm.0.Langlands.AbelianVariety.tateWeilRoot_isFinite' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Langlands.AbelianVariety.FiniteField.TateWeilForm.0.Langlands.AbelianVariety.tateWeilRoot_etale' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Langlands.AbelianVariety.FiniteField.TateWeilForm.0.Langlands.AbelianVariety.integralPair_monodromy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'_private.Langlands.AbelianVariety.FiniteField.TateWeilForm.0.Langlands.AbelianVariety.rationalPair_monodromy' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
'Langlands.AbelianVariety.tateRationalWeilForm_monodromy_similitude' depends on axioms: [propext,
 Classical.choice,
 Quot.sound]
```
