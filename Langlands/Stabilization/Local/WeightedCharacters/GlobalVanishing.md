# Global vanishing in the absence of relevance

`GlobalVanishingStatement` concerns both the nonrelevant case of the first
proposition and the second proposition of Mœglin–Waldspurger, *Stabilisation
de la formule des traces tordue*, vol. 2, X.4.9, pp. 1202–1203. In the
first case the transfer to $\tilde M$ is defined to be zero. In the second,
$M'$ corresponds to no Levi space of $\tilde G$. The definition (3) and
the reordering (4)–(5) still use the dual Levi indices in both cases.
Accordingly the statement needs no ordinary induced character.

## The input from nonrelevant induction

Fix the original test, an intermediate datum $L'$ and a relative imaginary
twist. The entries indexed by the upper translates are the **individual**
stable semi-global characters on the transfers, before multiplication by
$i_{L'}(\tilde G,G'(s))$. For almost every twist assume this vector is in
the complex span of the tensors in `NonrelevantTensor`. This is the
induction expansion needed to apply the lemma of X.4.7, p. 1199, to (5).
The span permits different decompositions for different intermediate data
and finite linear combinations of representations and tests.

There are two ways to supply a tensor, corresponding to the two parts of
`PlaceVanishingStatement`.

* `atPlace` supplies compatible factored constant terms, convergence and a
  place where the inducing datum is nonrelevant. At that place the local
  terms satisfy the descent and character separation hypotheses in
  `LocalCharacter.NonrelevantInduction`.
* `auxiliary` supplies the fixed lifts of a `LeviSeries`, convergence and
  the realization by the regular expansion of VI.6.10 at almost every
  height. This case uses `Descent.AuxiliaryDescentStatement` and its
  transfer hypotheses as in `PlaceVanishing`.

Each constructor specifies an injection of the upper translates into its
semi-global indices, preserving their coefficients. Contributions outside
the image must be zero. The hypotheses describe the realization of the
induction expansion. Deriving these realizations from a classification of
stable representations is outside this statement.

The conclusions are the almost everywhere vanishing of (5) for each
intermediate datum and the vanishing of the global endoscopic weighted
character (3) on the given test. The global step uses the convergent
expansion of `GlobalExpansionStatement` with the quasi-automorphic family
and its stable weights unchanged.
