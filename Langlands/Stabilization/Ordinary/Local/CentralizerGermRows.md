# Regrouping the weighted expansions on a connected centralizer

In the proof of Lemma 9.2 of Arthur, *The local behaviour of weighted
orbital integrals*, pp. 271–272, one expands the weighted integrals
arising in descent and interchanges the sums over parabolics and Levi
subgroups. `CentralizerGermRowsStatement` gives the finite regrouping
step for the distributional version of the argument in
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*,
vol. 1, III.4.2, p. 361.

Each `CentralizerGermRow` consists of a Levi inclusion with source $R$,
a centre whose fibre contains the identity, and a `RawOrbitalExpansion`
with geometric coefficients. The expansion is evaluated on a given
test $d_p f$ for each index $p$. In the application $p$ runs through
centralizer parabolics, and $o$ is the full one. The statement allows
any finite family of these expansions with the following properties.

* Equisingular support for the distinguished row is contained in that
  for each row.
* A map $\pi_p$ labels each summand by an ambient Levi index.
  `none` denotes the top on either side. The ambient top occurs
  exactly for $p=o$ and the top summand of that row when `SameSplit`
  holds. This condition identifies the two split components by an
  isomorphism commuting with their inclusions into the ambient group
  via the connected centralizer slice.
* When the split components agree, the test $d_o f$ and the image of
  the class of $f$ under a specified linear map $c$ agree against all
  distributions of the distinguished output fibre.

For each ambient test, on sufficiently nearby geometric inputs in the
equisingular support of row $o$, the sum of the weighted integrals equals
the sum of `centralizerColumn` over proper ambient indices plus one
term. This term is the transpose of $c$ applied to the top coefficient
of row $o$, evaluated at the test, or zero if the split components differ.
The neighbourhood can depend on the test. The parabolic descent formula,
the geometric construction of the labels, and the interpretation of the
proper columns are separate from this regrouping.
