# Proof: strict henselianity of a discrete valuation ring over a finite separable extension

The module proves
`Langlands.CommutativeAlgebra.strictHenselianFiniteSeparableDvrExtension :
StrictHenselianFiniteSeparableDvrExtensionStatement.{u}`
(statement page:
`Langlands/CommutativeAlgebra/StrictHenselianFiniteSeparableDvrExtensionStatement.md`).
Let `W` be a strictly Henselian discrete valuation ring with fraction field `L`, let `L'` be a
finite separable extension of `L`, and let `W'` be a discrete valuation ring with fraction
field `L'` and a local homomorphism `W → W'` compatible with `W → L → L'`. Then `W'` is a
Henselian local ring with separably closed residue field.

## The proof

Write `B = integralClosure W L'`.

1. *The integral closure.* By the Library module
   `StacksFrontier.RingTheory.DiscreteValuationRing.HenselianIntegralClosure`, `B` is a
   Dedekind domain (`isDedekindDomain_integralClosure`, Krull–Akizuki), a local ring
   (`isLocalRing_integralClosure`, which uses that `W` is Henselian), a discrete valuation
   ring (`isDiscreteValuationRing_integralClosure`), and `L'` is its fraction field
   (`isFractionRing_integralClosure`). Mathlib's `IsIntegralClosure.finite` makes `B` a finite
   `W`-module, since `W` is Noetherian and integrally closed and `L'/L` is finite separable.
2. *The inclusion `B → W'`.* `W'` is integrally closed with fraction field `L'`, so `B` lies
   in `W'`: the Library map `IntegralClosureDvrCenter.toRing W W' L'`, written `φ` here, is an
   injective ring homomorphism restricting to `W → W'` on `W`
   (`IntegralClosureDvrCenter.toRing_injective`, `toRing_algebraMap`). By
   `IntegralClosureDvrCenter.centerIdeal_eq_comap` and `centerIdeal_isMaximal` (the maximal
   ideal of `W` is nonzero and `W → L'` is injective), the preimage of the maximal ideal of
   `W'` under `φ` is a maximal ideal of `B`, hence the maximal ideal of the local ring `B`.
   So `φ` maps the maximal ideal of `B` into the maximal ideal of `W'`.
3. *`φ` is onto.* Let `z ∈ W'` with image `x ∈ L'`. As `B` is a valuation ring with fraction
   field `L'` (`ValuationRing.isInteger_or_isInteger`), either `x ∈ B`, and then `z = φ(x)`,
   or `x ≠ 0` and `x⁻¹ = b ∈ B`. If `b` is a unit of `B`, then `x = b⁻¹ ∈ B`. Otherwise `b`
   lies in the maximal ideal of `B`, so `φ(b)` lies in the maximal ideal of `W'`; but
   `φ(b) · z = 1` in `W'`, a contradiction.
4. *Conclusion.* `φ` is therefore a `W`-algebra isomorphism `B ≃ₐ[W] W'`, so `W'` is a finite
   `W`-module. The Library theorem `finiteLocalHenselian` (Stacks Tag 04GH: a finite algebra
   over a Henselian local ring whose underlying ring is local is Henselian) gives
   `HenselianLocalRing W'`. The residue field of `W'` is finite over that of `W`
   (Mathlib's instance `IsLocalRing.ResidueField.finite_of_module_finite`), hence algebraic,
   and Mathlib's `Algebra.IsAlgebraic.isSepClosed` (an algebraic extension of a separably
   closed field is separably closed) gives `IsSepClosed (ResidueField W')`.

## Sources

The argument is the one sketched on the statement page: Stacks Project, Remark 15.113.6
(Tag 09E8) for the finite integral closure over a Henselian discrete valuation ring, and
Lemma 10.153.4 (Tag 04GH) for Henselianity of finite local algebras over a Henselian ring;
compare Bosch, Lütkebohmert and Raynaud, *Néron Models* (1990), §2.3, Proposition 4. Step 3 is
the maximality of a valuation ring for domination among local subrings of its fraction field.
