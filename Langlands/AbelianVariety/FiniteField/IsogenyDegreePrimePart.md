# Isogeny degree and the geometric kernel

Let \(f:A\to B\) be an isogeny over a field \(k\) of exponential characteristic
\(q\). The theorem `isogeny_finrank_eq_pow_mul_card_kernel` expresses the
finite flat rank of \(f\) at any point of \(B\) as
\[
q^n\lvert\ker(f)(\Omega)\rvert
\]
for some \(n\), where \(\operatorname{Spec}\Omega\to\operatorname{Spec}k\) is
any algebraically closed field-valued point.

The proof uses the generic fibre of \(f\). If \(x\) is the generic point of
\(A\), that fibre over \(f(x)\) is \(\operatorname{Spec}\kappa(x)\) by
`Scheme.Hom.isIso_asFiberHom_genericPoint`. Its points over an algebraic
closure of \(\kappa(f(x))\) are the embeddings of \(\kappa(x)\) over
\(\kappa(f(x))\). Translation by a point of the fibre identifies it with
the kernel on geometric points. The isogeny is surjective on points over the
algebraic closure, so such a point exists.

The kernel scheme is finite over \(k\). A \(k\)-algebra map from its affine
coordinate ring to an algebraically closed extension takes every element to
an element integral over \(k\). That element lies in the image of the embedded
algebraic closure of \(k\), since its minimal polynomial splits there. The
embedding therefore induces a bijection on kernel points. This transports the
separable degree computed at the generic fibre to the cardinality over
\(\Omega\). The field degree is the product of the separable and inseparable
degrees. The inseparable degree is a power of \(q\), and the field degree
equals the finite flat rank by `Scheme.Hom.fiberDegree_genericPoint`.

This is the separable-degree calculation underlying the comparison of the
\(\ell\)-parts of degree and determinant in Mumford, *Abelian Varieties*,
2nd ed. (1974), §19, Theorem 4, printed pp. 180–181.

## Axiom check

```text
'_private.Langlands.AbelianVariety.FiniteField.IsogenyDegreePrimePart.0.Langlands.AbelianScheme.natCard_algHom_eq_of_isAlgClosed' depends on axioms: [propext, Classical.choice, Quot.sound]
'_private.Langlands.AbelianVariety.FiniteField.IsogenyDegreePrimePart.0.Langlands.AbelianScheme.natCard_finiteScheme_points' depends on axioms: [propext, Classical.choice, Quot.sound]
'Langlands.AbelianScheme.isogeny_finrank_eq_pow_mul_card_kernel' depends on axioms: [propext, Classical.choice, Quot.sound]
```
