# Proof of the label bound for maximal simple types

`glMaximalSimpleTypeLabelBound` proves `GLMaximalSimpleTypeLabelBoundStatement` for all universe levels of the field and of the representation carriers. Let \(F\) be a nonarchimedean local field with \(q_F\) residue elements, and let \(N\ge 1\). The statement has two clauses, and the proof proves them separately.

- **Positive depth.** Given \(t\) and \(m\ge 1\), `exists_maximalPositiveDepthLabelMap` (in `MaximalTypePositiveDepthLabels`) provides the map from `glMaximalSimpleTypesAt N F t m` to `extendedLabelSet m t (N / t) qF`. All its values satisfy `Label.e p = 1`, and equal values give conjugate pairs. The hypotheses \(t\ge 1\) and \(t\mid N\) of the statement are not needed. The map uses the simple-character label of BK94 together with a polynomial coordinate that labels the finite cuspidal class of the type over its simple character.
- **Level zero.** `exists_maximalLevelZeroLabelMap` (in `MaximalTypeLevelZeroLabels`) provides the map from `glMaximalLevelZeroSimpleTypes N F` to `degenerateLabelSet N qF` with conjugate fibers. It labels the cuspidal representation of \(\mathrm{GL}_N(k_F)\) obtained by reduction on the standard integral matrix subgroup.

The supporting modules are `AdditiveCharacterUnitComparison`, `DefiningSequenceUnitScaling`, `SimpleCharacterUnitScaling` and `SimpleTypeAdditiveCharacter`, which together give a common admissible additive character. `MaximalTypeCuspidalLabels` gives the finite cuspidal class labels, and `PairConjugacyEquivalences` gives coordinate changes for conjugate pairs. The additive comparison holds over any nonarchimedean local field, so the theorem has no restriction on the characteristic.

## Sources

The proof follows Bushnell–Kutzko, *Simple types in GL(N): computing conjugacy classes* (1994), (3.7)–(3.8), printed pp. 125–126. The literature ID is `bushnell-kutzko-1994-simple-types-conjugacy-classes` and the retained SHA-256 is `fd2077476192d9db15188feea9ff73774fe96296a2a31412d612f2081581efaa`. Maximality, as period one of the centralizer order, follows Bushnell–Kutzko, *The admissible dual of GL(N) via compact open subgroups* (1993), printed p. 204. The literature ID is `bushnell-kutzko-1993-admissible-dual-gln` and the retained SHA-256 is `811693b94c03fcbc2cfe33955bc5a00b0fc0b5645ca343f8cc1a3c6511de9c73`.
