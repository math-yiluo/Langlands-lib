# Proof of cancellation under rational dilation

`nonstandardModulus` proves `NonstandardModulusStatement` by separating the product formula from the determinant calculation in Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, VI.5.7, p. 700. In the proof of the opening lemma, replacing the toral correspondence by its multiple by $b$ induces the dilation $X \mapsto bX$. Here $q$ denotes that nonzero rational scalar. We treat the half-discriminants for families with a common quotient dimension.

`Dilation.product` splits the places into the infinite and finite parts. At infinity the local modulus is the absolute value raised to the place multiplicity. At finite places `TraceFormula.cyclicInductionPlaceAbs_eq_finiteCompletionResidueAbs` identifies it with the norm in the completion. A unit in the local integer ring has valuation one, hence norm one. This bounds the multiplicative support by the finite part of the given set. Reindexing that product by the equivalence between finite places and height-one primes gives Mathlib's `NumberField.prod_abs_eq_one`. Multiplicativity and compatibility with powers follow from the two local formulas, so the product identity holds also for every natural power.

`Dilation.determinant` uses linearity of the adjoint map and proves that scaling by a nonzero scalar preserves its kernel. After identifying the two quotients, equality of their induced operators up to the scalar follows by checking representatives. `LinearMap.det_smul` supplies the power of the scalar. Writing $d_v = \dim_{F_v}(\mathfrak g_v/\ker(\operatorname{ad} X_v))$, we get

$$
\operatorname{orbitFactor}(qX_v)
  = \sqrt{|q^{d_v}|_v}\,\operatorname{orbitFactor}(X_v).
$$

When every $d_v$ equals $d$, nonnegativity of the moduli allows `Real.sqrt_prod` to combine the extra factors into $\sqrt{\prod_{v\in V}|q^d|_v}=1$. No division by a Lie discriminant is needed, so this also covers vanishing determinants.
