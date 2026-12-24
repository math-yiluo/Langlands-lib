# Central translates on one stable transfer fibre

This is the deduction at one stable distribution in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 1, III.7.4(i)–(ii),
pp. 402–405, in particular (3)–(4) on p. 404. It includes the
nonexceptional class comparison used in III.7.5(i), p. 405.

Fix a Levi datum indexed by $i$ in the local comparison inputs and
one stable parameter $c$. `FibreExpansion` uses the Levi transfer and
the actual family of ambient entries at $i$. Its distribution $\delta$
lies in the local stable dual at $c$. Write $v$ for its ordinary
transfer. The chart has positive relative rank. Its coordinates $z(a)$,
measures, radius, greatest lattice and generic equisingular support are
those of `CentralChart`. The primed family is evaluated at $\xi(a)$
using the integral matrix of the split isogeny. Its transfer must equal
the central translate of $v$ near one in general position.

`LocalCoefficient.Develops` expresses a scalar expansion before clearing
the common denominator $N$. It uses equivalence modulo power-saving
errors and equality of germs modulo locally Haar-null sets, as in
II.3.1–4, pp. 276–285. For each test there are three contributions.

1. The constant is the integral at the original input.
2. The intermediate terms use the same induced distributions in both
   expansions, evaluated by the corresponding intermediate integrals.
3. The ambient term is the sum over lattice classes of the tested
   logarithmic tensors. The ordinary weights incorporate the signs.
   `ClassReduction` gives the II.3.8 convention for the endoscopic side.

The two expansions, as supplied by II.3.2 and II.3.9 in the application,
are hypotheses. The endoscopic expansion evaluates the *individual*
integral at $i$. The comparison on translated inputs uses descent of the
family from `ComparisonInputs`. The source fibre, root and descent
hypotheses in `LocalCoefficient` and `ClassReduction` are required as
well. In particular the input data do not assert the equality of the
ambient tensors at the exceptional maximal class.

`FibreComparisonStatement` identifies the stable support and gives
membership of $v$ in `comparisonGenerators`. If no parameter is
exceptional it gives all the class comparisons without a regular
integral hypothesis. In general, under the indicated induction
hypotheses, equisingular expansions and regular comparison, it gives
all the class comparisons and equality of the individual endoscopic
integral at $\delta$ with the ordinary integral at $v$. This is an
implication at a single fibre. It does not construct these geometric
or analytic inputs for all groups.
