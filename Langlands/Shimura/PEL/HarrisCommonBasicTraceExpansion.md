# The common basic trace expansion for the Harris similitude group

Notation: \(G\) is the group of real points of the Harris similitude group, \(G_1=\{|\nu|=1\}\) its signed norm-one slice, and \(K_\infty\) the archimedean centralizer. A representation is a `RealRepresentation D C`.

`HarrisCommonBasicTraceExpansionStatement` is a Harris-specific formulation that combines two premises already in the Library: `HarrisBiFiniteBasicTraceExpansionDataStatement` (module `Langlands.Shimura.PEL.HarrisBasicTraceTestRestriction`) and `HarrisCompactBasicTraceExpansionStatement` (module `Langlands.Shimura.PEL.HarrisEulerPoincareTemperedExtensionReduction`). It takes the union of their clauses, with one choice of witnesses for all of them and with the trace clause of the second premise, which covers every left \(K_\infty\)-finite test. Its scope is the Harris group: a fixed central character, integration over the signed norm-one slice \(G_1\), and left-finite tests. All the data are fixed before any test function. The statement is not proved here.

Its mathematical origin is the following.

- The integral generation of the Grothendieck group of Harish-Chandra modules by the basic (standard) representations is due to Harish-Chandra and Zuckerman. Clozel–Delorme 1990, §5.2, p. 212, recall it for groups with compact centre: an irreducible module is an integral combination of basic representations with its own infinitesimal character. Traces of finite-length modules are \(\mathbb Z\)-linear on that group.
- Clozel–Delorme 1990, Théorème 1, p. 195, describe the traces of basic representations as Paley–Wiener functions of the parameter, for bi-\(K\)-finite tests.
- Clozel–Delorme 1990, §1.3 and §2.1, p. 198, give the compact model of an induced representation, which does not depend on the parameter, and the decomposition of a unitarily induced basic representation into tempered constituents. These are the origin of clause 3.
- The detector of clause 2 comes from the scalar of a Casimir element on an induced representation, which is a quadratic polynomial in the induction parameter (Clozel–Delorme 1990, p. 214). Knapp 1986, Proposition 8.22, pp. 225–226, gives the infinitesimal character \(\Lambda_\sigma+\nu\) of an induced representation.
- Kottwitz 1992, p. 657, uses an expansion in standard characters with integer coefficients, inside the packet of a regular infinitesimal character, and evaluates it on a pseudo-coefficient.

Let \(\chi\) be a character of the centre of \(G\) and \(\mu\) a Haar measure on \(G_1\). For every non-tempered \(P\) with central character \(\chi^{-1}\), the statement gives tempered representations \(Q_i\) with integers \(a_i\), and basic trace families \(B_j\) (`BasicTraceFamily`) with points \(\nu_j\) and integers \(b_j\). They satisfy the following clauses.

1. Each \(Q_i\) is tempered, has central character \(\chi^{-1}\), and has the same scalar actions of the centre of the enveloping algebra as \(P\).
2. For each family there is a central element \(z\), a coordinate \(i\) that determines the real parameter \(t\), and a nonconstant polynomial \(p\). Whenever \(z\) acts on a constituent at \(t\) by a scalar \(c\), \(c=p(t_i)\).
3. For each family and each real \(t\), the sum of the finite parts of the constituents at \(t\) is \(K_\infty\)-equivalent to the sum at \(0\) (`HarrisCompactFamilyEquivalent`).
4. Represent each family \(B_j\) by its constituents at \(0\). Then \(P-\sum_i a_iQ_i-\sum_j b_jB_j(0)\) is zero as a virtual \(K_\infty\)-module (`HarrisCompactVirtualZero`). That is, the sums of the positive and of the negative terms, with multiplicities, have \(K_\infty\)-equivalent finite parts.
5. For every test function \(f\) whose left \(K_\infty\)-translates span a finite-dimensional space, and every family of traces \(c_i\) of \(f\) on the \(Q_i\), \(P\) has trace \(\sum_i a_ic_i+\sum_j b_j\,\mathrm{tr}\,B_j(f,\nu_j)\) at \(f\).

Clauses 1, 2 and 5 are the clauses of `HarrisBasicTraceExpansionDataStatement`, with the trace identity in the form of the trace predicate. Clauses 1 (without the scalar actions), 3, 4 and 5 are `HarrisCompactBasicTraceExpansionStatement`. Here one choice of witnesses serves all clauses.

The module proves the following consequences.

- `harrisCompactBasicTraceExpansion_of_common` derives `HarrisCompactBasicTraceExpansionStatement` by dropping clause 2 and the scalar actions in clause 1.
- `harrisBasicTraceExpansionData_of_common` derives `HarrisBasicTraceExpansionDataStatement`. Take a left-finite test \(f\). By `isTraceClass_integratedTestFunction_of_isFiniteVector`, \(f\) acts on each \(Q_i\) by a trace-class operator. By `hasTrace_iff_integratedTestFunction`, its operator trace is then a trace of \(f\) on \(Q_i\). Clause 5 gives a trace of \(f\) on \(P\), and the same equivalence turns it into the identity of operator traces.
- `harrisBiFiniteBasicTraceExpansionData_of_common` derives `HarrisBiFiniteBasicTraceExpansionDataStatement`, by restricting the previous identity to bi-finite tests. A test whose two-sided \(K_\infty\)-translates span a finite-dimensional space is left-finite, because its left translates lie in that span.
- `harrisBasicTraceExpansion_of_common` derives `HarrisBasicTraceExpansionStatement` for every finite-dimensional irreducible coefficient, by `harrisBasicTraceExpansionReduction`.
- `harrisEulerPoincareTemperedExtension_of_common` shows that the common statement implies `HarrisEulerPoincareTemperedExtensionStatement`, by `harrisEulerPoincareTemperedExtensionReduction` applied to the compact expansion. That statement keeps its own hypotheses: an irreducible finite-dimensional coefficient with central character \(\chi\), and a left \(K_\infty\)-finite test whose trace on every tempered representation with central character \(\chi^{-1}\) is the Euler–Poincaré characteristic.

The five consequences are conditional: each takes `HarrisCommonBasicTraceExpansionStatement` as its premise, and this file does not prove that premise.
